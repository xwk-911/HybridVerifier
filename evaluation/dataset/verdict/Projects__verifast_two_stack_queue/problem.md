# Two-stack FIFO composition

Build a back stack from the integer input and drain it through a front stack into the output. When the front stack is empty, reverse-transfer the back stack through the existing pop/push APIs. The abstract queue is front++rev(back). The output must equal the input sequence exactly, both stack objects and every node must be released, and the input remains unchanged. Empty input, duplicates and arbitrary signed values are supported. The length is at most10000.

The pinned VeriFast stack has existing proof annotations. The queue representation, transfer, fill/drain and complete client are new compositions. Project policy requires all-body native export and VC typechecking; implementation proofs remain pending.
