/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallLayer
public import PlasmaLean.Design.CircularWallTubeFactor

/-! # Signed volume change under a normal graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

namespace CurvedFace
variable (i : CurvedFace)

def change (v : Label) (P : Space → ℝ) :=
  (∫ y in i.tube '' layer (fun _ => 0) v, P y) -
  (∫ y in i.tube '' layer v (fun _ => 0), P y)

theorem signed_tube {d : ℝ} (pd : 0 < d)
    (inj : InjOn i.tube (Ioo (-d) d ×ˢ angularOpen))
    {v : Label} (cv : Continuous v) (small : ∀ q, |v q| < d)
    {P : Space → ℝ} (cp : ContinuousOn (P ∘ i.tube) (Icc (-d) d ×ˢ univ)) :
    i.change v P = ∫ z, i.area z * (∫ r in (0:ℝ)..v z,
      P (i.ray z r) * i.factorAt (r,z)) ∂cellMeasure ∧
    Integrable (fun z => i.area z * (∫ r in (0:ℝ)..v z,
      P (i.ray z r) * i.factorAt (r,z))) cellMeasure := by
  let k : BoxPoint → BoxPoint := fun p => (max (-d) (min d p.1),p.2)
  have ck : Continuous k := by unfold k; fun_prop
  have maps : MapsTo k univ (Icc (-d) d ×ˢ univ) :=
    fun p _ => ⟨⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩,trivial⟩
  let F := fun p => boxJac cartEquiv i.tube p * P (i.tube (k p))
  have cf : Continuous F := i.jac_continuous.mul (continuousOn_univ.mp
    (cp.comp ck.continuousOn maps))
  have fix (p : BoxPoint) (hp : p.1 ∈ Icc (-d) d) : k p = p := by
    simp [k,min_eq_right hp.2,max_eq_right hp.1]
  have aux {u w : Label} (cu : Continuous u) (cw : Continuous w)
      (a : ∀ z, -d < u z) (b : ∀ z, w z < d) :
      (∫ y in i.tube '' layer u w, P y) = ∫ p in layer u w, F p := by
    have sub : layer u w ⊆ Ioo (-d) d ×ˢ angularOpen := fun p hp =>
      ⟨⟨(a _).trans hp.2.1,hp.2.2.trans_lt (b _)⟩,hp.1⟩
    have m := measurable_layer cu cw
    rw [cell_change cart_preserves m (fun p _ =>
      (i.tube_analytic i.normal_analytic p trivial).differentiableAt) (inj.mono sub)]
    apply setIntegral_congr_fun m
    intro p hp
    simp only [F,fix p (Ioo_subset_Icc_self (sub hp).1)]
  have eq (z : Plane) : i.area z * (∫ r in (0:ℝ)..v z,
      P (i.ray z r) * i.factorAt (r,z)) = ∫ r in (0:ℝ)..v z, F (r,z) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r hr
    have mem : r ∈ Icc (-d) d := by
      have hv := abs_lt.mp (small z)
      exact ⟨(le_min (by linarith) hv.1.le).trans hr.1,hr.2.trans (max_le pd.le hv.2.le)⟩
    have nz : 0 < i.area z := jac_positive i.toClockFace z
    simp only [F,fix (r,z) mem,factorAt]
    change i.area z * (P (i.tube (r,z)) * _) = _
    field_simp
  simp_rw [eq]
  refine ⟨?_,signed_integrable cv cf⟩
  unfold change
  rw [aux continuous_const cv (fun _ => neg_lt_zero.mpr pd) (fun z => (abs_lt.mp (small z)).2),
    aux cv continuous_const (fun z => (abs_lt.mp (small z)).1) (fun _ => pd),signed_layer cv cf]

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
