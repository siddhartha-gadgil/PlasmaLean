/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.DommaschkQA2RRankData
public import PlasmaLean.Certificates.KernelFact

/-!
# Kernel check of jets of `B_2` at `x_*`, chunk 0 (QA2R field)

The tabulated values `tab 2 α` for the multi-indices `α` of `chunk 0` agree with the exact
values `jvQ 2 α` of the formal derivatives of the QA2R field at `x_* = (1, 0, 1/32)` (kernel
evaluation, `kernel_fact`). On-demand module: about 7 GB, built alone (checked by
`scripts/check_axioms_heavy.lean`).
-/

public section
namespace PlasmaLean.Design.DommaschkQA2R

/-- **Jets of `B_2` at `x_*`, chunk 0**, are the tabulated values (kernel evaluation). -/
theorem tab_check_20 : ((chunk 0).all fun α => jvQ 2 α == tab 2 α) = true := by kernel_fact

end PlasmaLean.Design.DommaschkQA2R
