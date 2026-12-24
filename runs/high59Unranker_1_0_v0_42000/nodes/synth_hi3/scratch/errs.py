import json,re,sys
d=json.load(open(sys.argv[1]))
print('valid:',d.get('is_valid'),'axioms:',d.get('used_axioms'))
m=d.get('error_message') or ''
for blk in re.split(r'\n(?=Line \d+ \()', m):
    lines=blk.split('\n')
    print('\n'.join(lines[:6])[:700]); 
    g=[l for l in lines if l.startswith('⊢')]
    if g: print('  GOAL:', g[-1][:600])
    print('======')
