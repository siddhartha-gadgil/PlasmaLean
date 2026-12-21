/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.SmoothDivision

/-! # The smooth limit of a field divided by the radius -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Filter Topology
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Quotient by the radius, with the first derivative as its value at zero. -/
def divided (f : ℝ → E → F) (r : ℝ) (x : E) :=
  if r = 0 then deriv (fun t => f t x) 0 else r⁻¹ • f r x

theorem divided_smooth [CompleteSpace F] {f : ℝ → E → F} {x : E}
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) (0,x)) (z : ∀ y, f 0 y = 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (divided f)) (0,x) := by
  obtain ⟨reg,eq⟩ := divide_first (contDiffAt_infty.mp h)
  apply (contDiffAt_infty.mpr reg).congr_of_eventuallyEq
  have c : ContDiffAt ℝ 1 (Function.uncurry f) (0,x) := h.of_le (by simp)
  filter_upwards [eq,c.eventually (by simp)] with p hp cp
  rcases p with ⟨r,y⟩
  by_cases hr : r = 0
  · subst r
    have d := (cp.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) y))
    change HasDerivAt (fun t => f t y) (fderiv ℝ (Function.uncurry f) (0,y) (1,0)) 0 at d
    simp [Function.uncurry,divided,divideFirst,d.deriv]
  · change f r y - f 0 y = r • divideFirst (Function.uncurry f) (r,y) at hp
    rw [z,sub_zero] at hp
    change divided f r y = _
    simp only [divided,hr,↓reduceIte,hp,inv_smul_smul₀ hr]

end PlasmaLean.Circular.CoilControl
