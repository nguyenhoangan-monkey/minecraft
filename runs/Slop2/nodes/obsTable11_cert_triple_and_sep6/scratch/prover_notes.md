# Prover notes: obsTable11_cert_triple_and_sep6

Idea: closed finite computation (certificate). The statement quantifies over the finite type
`Fin 64 × Fin 64`; for each pair the body is an equality of closed `BitVec 64` terms built from
the literal tables `sep6Obs11` (6 rows) and `obsTable11` (64 rows) via the structurally recursive
`orMaskList11`. `Fin` bounded quantifiers have `Decidable` instances, `BitVec` has `DecidableEq`,
so the proposition is decided by evaluating its `Decidable` instance in the kernel
(`decide +kernel`, no `native_decide`). The value is `true`: the planner's script checked all 4096
pairs with the exact semantics (0 failures). No further mathematics needed.
