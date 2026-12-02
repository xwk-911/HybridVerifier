# Complete native export; implementation proof pending

All 9 implemented bodies and all 79 native VC interface fields have passed fresh
export and model/VC typechecking. The proof dependency closure additionally
compiles math_audit.v with eight closed mathematical lemmas for subtree sizes,
ancestor totals, count bounds and count-path length/last value. Each lemma's
Print Assumptions is closed under the global context.

Subtree owns child links, the parent backlink, the exact cached count and both
descendants. Above owns ancestor fields and complete sibling subtrees while
excluding the focus. Its count parameter can differ from the newly changed
child's size until recursive fixup repairs each ancestor. View joins the two
resources; parent navigation recombines one ancestor into the focused subtree.

The client receives an arbitrary existing valid tree, inserts one left leaf,
exports every updated count from the old focus to the root, and consumes the
complete tree. The whole resulting tree is bounded by 10000 nodes.

Implementation proofs are intentionally skipped under the project-task policy.
The eight mathematical lemmas prove model properties, not the 79 native C
obligations. Native typechecking and finite actual-C tests are separate evidence;
no admitted implementation proof templates are installed.
