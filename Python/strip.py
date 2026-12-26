import re
import sys

MODS = r'(?:(?:@\[[^\]]*\]|public|noncomputable|private|protected|partial|unsafe|local|scoped)\s+)*'

TOP_LEVEL_RE = re.compile(
    rf'^(?:@\[|{MODS}'
    r'(?:module|import|open|namespace|end|section|variable|universe|export|attribute|set_option|'
    r'def|theorem|lemma|example|instance|class|structure|inductive|abbrev|axiom|opaque|macro|syntax|notation)\b)'
)

STRIP_BODY_RE = re.compile(
    rf'^{MODS}(?:theorem|lemma|example|instance|def)\b'  # drop `|def` if you want to keep def bodies
)



def strip_comments(code: str) -> str:
    """Remove -- and nested /- ... -/ comments while preserving string literals."""
    out = []
    i, n = 0, len(code)
    block_depth = 0
    in_string = False

    while i < n:
        c = code[i]
        nxt = code[i:i+2]

        if block_depth > 0:
            if nxt == '/-':
                block_depth += 1
                i += 2
            elif nxt == '-/':
                block_depth -= 1
                i += 2
            else:
                if c == '\n':
                    out.append('\n')  # preserve line structure
                i += 1
        elif in_string:
            out.append(c)
            if c == '\\' and i + 1 < n:
                out.append(code[i + 1])
                i += 2
            else:
                if c == '"':
                    in_string = False
                i += 1
        else:
            if c == '"':
                in_string = True
                out.append(c)
                i += 1
            elif nxt == '/-':
                block_depth = 1
                i += 2
            elif nxt == '--':
                while i < n and code[i] != '\n':
                    i += 1
            else:
                out.append(c)
                i += 1

    return ''.join(out)


def find_top_level_assign(line: str, paren_depth: int) -> tuple[int, int]:
    """
    Find index of `:=` at paren_depth == 0 (ignoring default args like `(x := 0)`).
    Returns (index_or_-1, updated_paren_depth).
    """
    i, n = 0, len(line)
    in_string = False
    while i < n:
        c = line[i]
        if in_string:
            if c == '\\':
                i += 2
                continue
            if c == '"':
                in_string = False
        else:
            if c == '"':
                in_string = True
            elif c in '([{':
                paren_depth += 1
            elif c in ')]}':
                paren_depth = max(0, paren_depth - 1)
            elif paren_depth == 0 and line[i:i+2] == ':=':
                return i, paren_depth
        i += 1
    return -1, paren_depth


def strip_lean_proofs(code: str) -> str:
    code = strip_comments(code)
    out = []
    state = 'NORMAL'  # NORMAL | IN_HEADER | SKIPPING_BODY
    paren_depth = 0

    for line in code.splitlines():
        stripped = line.strip()
        is_unindented = (line == line.lstrip()) and bool(stripped)

        # A new unindented top-level declaration resets skipping
        if is_unindented and TOP_LEVEL_RE.match(stripped):
            if STRIP_BODY_RE.match(stripped):
                state = 'IN_HEADER'
                paren_depth = 0
            else:
                state = 'NORMAL'

        if state == 'SKIPPING_BODY':
            continue

        if state == 'IN_HEADER':
            # Handle equation-compiler proofs/functions (`| pat => ...`) without `:=`
            if stripped.startswith('|') and paren_depth == 0:
                out.append('  := sorry')
                state = 'SKIPPING_BODY'
                continue

            idx, paren_depth = find_top_level_assign(line, paren_depth)
            if idx != -1:
                head = line[:idx].rstrip()
                out.append(f'{head} := sorry' if head else ':= sorry')
                state = 'SKIPPING_BODY'
            else:
                out.append(line)
        else:
            out.append(line)

    result = '\n'.join(out)
    result = re.sub(r'\n{3,}', '\n\n', result)
    return result.strip() + '\n'


if __name__ == '__main__':
    if len(sys.argv) != 2:
        print("Usage: python strip_lean.py <file.lean>")
        sys.exit(1)

    with open(sys.argv[1], 'r', encoding='utf-8') as f:
        print(strip_lean_proofs(f.read()))
