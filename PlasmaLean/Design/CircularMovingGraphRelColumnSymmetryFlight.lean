/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGlobalEnergyVacuum

/-! # Translation of flights in a shrinking ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open RelJump

def shift (y : Space) (z : Phase) : Phase := (z.1+y,z.2)

theorem mp (y : Space) : MeasurePreserving (shift y) ν ν :=
  (measurePreserving_add_right volume y).prod (MeasurePreserving.id Species.μ)

def move (y : Space) : Total →L[ℝ] Total :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (mp y) (p := 1)).toContinuousLinearMap

theorem move_ae (y : Space) (f : Total) :
    ⇑(move y f) =ᵐ[ν] f ∘ shift y := by
  exact Lp.coeFn_compMeasurePreserving _ _

variable {m q : Fin 6 → ℝ} (pm : ∀ i, 0 < m i) (D H : Field) (y : Space)
    {T : ℝ} (R : ℝ)
    (e : ∀ s ∈ Icc 0 T, ∀ x ∈ closedBall (0:Space) (R-s), D.val s (x+y) = D.val s x)
    (b : ∀ s ∈ Icc 0 T, ∀ x ∈ closedBall (0:Space) (R-s), H.val s (x+y) = H.val s x)

include e b
theorem shift_run (q : Fin 6 → ℝ) {s t : ℝ} (hs : 0 ≤ s) (le : s ≤ t) (ht : t ≤ T)
    (z : Phase) (hz : z.1 ∈ closedBall 0 (R-t)) :
    run m q pm D H t s (shift y z) = shift y (run m q pm D H t s z) := by
  let d := lorentz (q z.2.1) D H (pm z.2.1)
  let p := (z.1,z.2.2)
  let γ := fun r => d.run t r p + (y,(0:Space))
  have h (r) (hr : r ∈ Icc s t) : HasDerivWithinAt γ (d.v r (γ r)) (Icc s t) r := by
    have j : (d.run t r p).1 ∈ closedBall 0 (R-r) := by
      have l := light (q z.2.1) D H (pm z.2.1) t r p
      rw [abs_of_nonpos (sub_nonpos.mpr hr.2)] at l
      rw [mem_closedBall]
      apply (dist_triangle _ z.1 _).trans
      rw [dist_eq_norm]
      change ‖(d.run t r p).1 - z.1‖ ≤ -(r-t) at l
      linarith [mem_closedBall.mp hz]
    have a : r ∈ Icc 0 T := ⟨hs.trans hr.1,hr.2.trans ht⟩
    have v : d.v r (γ r) = d.v r (d.run t r p) := by
      change Flight.force (m z.2.1) (q z.2.1) D H r (γ r) = Flight.force (m z.2.1) (q z.2.1) D H r (d.run t r p)
      simp only [γ,Flight.force,Prod.fst_add,Prod.snd_add,add_zero,e r a _ j,b r a _ j]
    rw [v]
    exact ((d.ode t r p).add_const (y,(0:Space))).hasDerivWithinAt
  have l := ODE.eqOn_nonautonomousSolution_of_hasDerivWithinAt d.v d.time d.lip
    ordConnected_Icc (right_mem_Icc.mpr le) h (left_mem_Icc.mpr le)
  symm at l
  change d.run t s (γ t) = γ s at l
  simp only [γ,Driver.start] at l
  change ((d.run t s (z.1+y,z.2.2)).1,z.2.1,(d.run t s (z.1+y,z.2.2)).2) = _
  rw [show (z.1+y,z.2.2) = p + (y,(0:Space)) by simp [p],l]
  simp [shift,run,p,d]

theorem shift_carry (q : Fin 6 → ℝ) {s t ρ : ℝ} (hs : 0 ≤ s) (le : s ≤ t) (ht : t ≤ T)
    (w : Total) :
    inside 0 (R-t) (move y (carry (transport m q pm D H 1) ρ s t w)) =
      inside 0 (R-t) (carry (transport m q pm D H 1) ρ s t (move y w)) := by
  rw [carried,carried,map_smul,map_smul,map_smul]
  congr 1
  rw [← sub_eq_zero,← map_sub,inside_zero]
  filter_upwards [Lp.coeFn_sub (move y (transport m q pm D H 1 s t w))
    (transport m q pm D H 1 s t (move y w)),move_ae y (transport m q pm D H 1 s t w),
    (mp y).quasiMeasurePreserving.ae (transport_ae m q pm D H 1 s t w),
    transport_ae m q pm D H 1 s t (move y w),
    (Species.preserves m q pm D H t s).quasiMeasurePreserving.ae (move_ae y w)] with z h a c i j hz
  rw [h,Pi.sub_apply,a,Function.comp_apply,c,i,Function.comp_apply,Function.comp_apply,j,
    Function.comp_apply,shift_run pm D H y R e b q hs le ht z hz,sub_self]

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
