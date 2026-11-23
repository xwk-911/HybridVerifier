#set page(paper: "a4", margin: 2cm)
#set text(size: 10pt)
= Current versus historical updater facts

The original rule is `WriteCPS.write_updater_sound`: if the effective PRE has a
model, the concrete write occurs, and the symbolic POST has that resulting
model, every NL atom returned by the updater must hold in the resulting world.
This rule is unchanged. Schema validation does not discharge this premise.

The archived real-model reply in
`records/program-point-20261103/nl-currentness-20261104/quality-review.json`
keeps the present-tense assertion “The vector is full” after `cap = newsize`.
The frozen transition binds entry size and capacity to the same value $c$ and
sets current capacity to $2c+1$, leaving size $c$. Taking $c=4$ satisfies the
archived arithmetic bounds: the resulting size is 4, capacity is 9, and a
four-byte element allocation occupies 36 bytes. Equality of the current two
fields is false. The original full-branch fact can instead remain a historical
statement about the entry values.

`CapacityCurrentness.v` models two distinct typed logical slots, defines
`current_full` as equality of their current stored values, and proves that the
capacity write falsifies it. Its final theorem instantiates the existing
WriteCPS soundness interface to refute an updater that copies this current-Full
atom through the write. Seven assumption checks are closed and an independent
Coq kernel checks the compiled result. These slots are not C byte offsets; the
English interpretation, complete native layout, realloc frame and source-level
refinement remain separate review or proof obligations.

The implementation change is generic prompt guidance about historical bindings,
affected clauses and consumed resources. It adds no axiom, changes no contract,
and supplies no semantic validator. The archived failure remains a failure.
New actual-model replies must be reviewed independently before declaring the
guidance effective, and the full performance and quality gates remain open.
