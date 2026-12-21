/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistAnnulus

/-! # Analytic meridional coordinates of the selected torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

def slice (R z : ℝ → ℝ → ℝ) (q : Plane) : Plane := (R q.1 q.2 - 1,z q.1 q.2)

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem slice_analytic (ak : AnalyticOnNhd ℝ (torusMap R z) univ) :
    AnalyticOnNhd ℝ (slice R z) univ := by
  have eq : slice R z = fun q => (Axis.radial q.2 (torusMap R z q) - 1,torusMap R z q 2) := by
    funext q
    apply Prod.ext
    · change R q.1 q.2 - 1 = cos q.2 * (R q.1 q.2 * cos q.2) +
        sin q.2 * (R q.1 q.2 * sin q.2) - 1
      linear_combination -R q.1 q.2 * sin_sq_add_cos_sq q.2
    · rfl
  rw [eq]
  intro q hq
  have co (i : Fin 3) := (contDiffAt_piLp (n := ⊤) 2).mp (ak q hq).contDiffAt i
  have c : ContDiffAt ℝ ⊤ (fun x : Plane => cos x.2) q := by fun_prop
  have s : ContDiffAt ℝ ⊤ (fun x : Plane => sin x.2) q := by fun_prop
  exact ((((c.mul (co 0)).add (s.mul (co 1))).sub contDiffAt_const).prodMk (co 2)).analyticAt

theorem slice_range (d : SectionWitness F R z ι) (inside : ∀ x, d.Z x ∈ F.LaunchDomain) :
    range (fun s => slice R z (s,0)) = range d.Z := by
  have ht : (0:ℝ) ∈ Ioo (-(2*π)) (2*π) := ⟨neg_neg_of_pos two_pi_pos,two_pi_pos⟩
  have eq (s : ℝ) : slice R z (s,0) = d.Z (-s) := by
    have init : F.u (d.Z (-s)) 0 = d.Z (-s) := (interior_subset (inside (-s))).1
    simp [slice,d.radial,d.height,d.turn.chart _ _ ht,init]
  apply Subset.antisymm
  · rintro _ ⟨s,rfl⟩
    exact ⟨-s,(eq s).symm⟩
  · rintro _ ⟨s,rfl⟩
    exact ⟨-s,by simp only [eq,neg_neg]⟩

end PlasmaLean.Circular.Construction.Flow.Persist
