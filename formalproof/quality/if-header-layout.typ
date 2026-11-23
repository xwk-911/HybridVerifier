#set page(paper: "a4", margin: 23mm)
#set text(size: 10pt)
= Unchanged brace layout outside a future if-header edit

The previous native and Python guards required whitespace after a complete
if-header. They rejected a same-line scope-opening brace even when the edited
byte range ended before it and every body/contract byte was unchanged. The
fixed six-case experiment consequently had zero native source-edit clones.
That historical result is retained; this layout correction alone does not
establish benefits on every benchmark or permit arbitrary CFG edits.

The native condition-specific line check now accepts whitespace and at most
one opening brace after the header. Prefix bytes must still be whitespace;
body tokens, closing/repeated braces and comments are rejected. The old
simple-statement/literal line check is unchanged. Python accepts the same
suffix shape. The brace stays outside the replaced byte range in both layers.
Native private-buffer comparison checks every prefix and suffix byte, current
lookup/dependency inventory, and exact parsed header extent independently of
the Python plan. The child parser still requires exactly one raw PP_IF.

Only the first wholly unvisited, untranslated future if in the current sibling
tail can change. Scope/control boundaries, pending/effects/fragments,
FrameRetention history, volatile/remapped source and macro history retain
their existing rejection rules. Real statements on later lines retain their
coordinates. Existing non-operation scope anchors inherited from the header's
last token are already rebased; they are not actual moved body operations.
No state, permission, proof verdict or missing ownership is granted by layout.

IfHeaderLayout.v reuses LiteralEditBytes and the existing actual SourceExec
checkpoint theorems. Fifteen closed checks specify the ASCII suffix scanner,
accept spaces/CR/tabs with one brace, reject additional tokens/braces, preserve
every byte outside the replaced range, and preserve body coordinates after
the next LF for arbitrary newline-free guards. The source-if specialization
executes the current guard from the original cut and retains invalid prefix
debt. This is not verified C/JSON/parser extraction or hash collision freedom.
The original native coordinate/parser/type and current cut/model/oracle
correspondence remain explicit interfaces, as do native calls and larger
control beyond SourceExec. The core1008-module theory is unchanged; this is a
separate quality module, requiring compiler and independent kernel receipts.

Native regressions include gradual/mixed execution, constant/two-way guards,
same-cut observation, multiple generations and parent reuse, CRLF/tabs and
before/after header targets. Body edits remain fallbacks. A deliberately
forged Python projection hiding body tokens on the header line must still
fail native checking and leave the old parent usable. Exact current-source
state/debt comparisons and repeated fixed-corpus evidence are separate gates.
