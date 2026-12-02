# Constant-time sentinel splice client

Build two sentinel lists from separate integer arrays. Append the second to the first by reusing the old sentinel and unlinking just one node, as in VeriFast iter.c llist_append. Drain the concatenated sequence to the output and release all node and container objects. Inputs remain unchanged; empty inputs, duplicates and all signed integer payloads are allowed. The combined length is at most10000.

Unlike per-element queue transfer, splice has no traversal or allocation. Its empty/nonempty branches release the second list object and one sentinel/head node. This task combines those existing modules with a new array client. Full native export and VC typechecking are required; implementation proofs are intentionally pending.
