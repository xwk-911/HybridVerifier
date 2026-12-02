# BST last-write-wins update and query client

Build a BST from signed integer keys and opaque pointer values, answer a separate query array, then release the full tree and root box. A repeated key overwrites its previous value. A missing key produces a null pointer. Stored null values are allowed. The output oracle is an independent linear scan through all input key/value pairs, retaining the last matching value. No payload pointer is dereferenced or freed; inputs remain unchanged. Both array counts are between0 and10000.

The VST iterative double-pointer insert, lookup and recursive free control flow is retained. Typed allocation boundaries and new batch wrappers are documented in the manifest. The heap frame owns the entire ancestor/sibling context while one cursor descends. All eight implemented bodies must be exported and every VC definition typechecked. Project implementation proofs are intentionally pending.
