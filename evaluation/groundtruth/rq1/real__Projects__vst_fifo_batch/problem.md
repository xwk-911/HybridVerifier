# Intrusive two-field FIFO batch client

Pair corresponding elements of two input arrays in intrusive FIFO nodes, enqueue them in order, drain both payload sequences into separate output arrays, release every dequeued node, and dispose the empty FIFO object. Both input arrays remain unchanged and both outputs exactly match their corresponding inputs. Empty arrays and arbitrary signed integer payloads are supported. Length is at most10000; all four buffers own disjoint storage.

The original VST FIFO keeps its tail field after the last removal. The adapted model allows that stored stale pointer when head is null; no empty-queue operation dereferences it. All nine bodies must be exported. The pinned queue source and VST proof are recorded; project implementation proofs are intentionally pending.
