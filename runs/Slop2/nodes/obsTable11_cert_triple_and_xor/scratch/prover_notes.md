# Prover notes: obsTable11_cert_triple_and_xor

Closed decidable statement about literal data: for all 4032 ordered pairs p != q of Fin 64,
the OR of the table rows whose bits p and q differ is all-ones. Blueprint s4 Python check:
0 bad pairs, minimum 19 selected rows. Proof: kernel evaluation of the Decidable instance
(`decide +kernel`) as a standalone top-level declaration. Fallback: 4 batches on p.
