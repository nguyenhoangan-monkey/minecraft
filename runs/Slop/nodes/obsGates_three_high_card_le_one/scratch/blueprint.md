# Blueprint: `obsGates_three_high_card_le_one`

A high obs-only output cannot be a direct observation input, by
`obsInput_output_lt_four`. So each such output is an obs-only gate.

Suppose two distinct high obs-only outputs are gates `ra < rb`. Size at most 3
forces `rb.val < 3`, so the earlier cone of `ra` has size at most 1. Then
`obsGate_cone_output_four` says the first high output is bit 4 and an earlier
constant gate exists. The only possible indices are constant gate 0, bit-4 gate
1, and second high gate 2. The second high output is then at least bit 5, and
its gate arguments can only be the bit-4 gate or the constant gate. That
contradicts `obsGate_after_w4_not_high`.

Two high obs-only outputs cannot share a gate, because outputs are injective.
