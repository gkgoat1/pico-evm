# Scope the extracted MUL inner loop

The generated reference has two nested loops: the partial-product row and carry propagation. The checked Thumb byte model is complete through `product_exact`, but the extracted Rust loop bridge is not yet implemented. Keep this task open until the Usize/index contracts are proved.
