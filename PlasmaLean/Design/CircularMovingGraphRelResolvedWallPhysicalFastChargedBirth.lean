/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedFusion

/-! # Physical birth spectra converge in the full phase norm -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Charged

variable {X : Total} {A : Calibrated} {P : Parameters}
    {q : Fin 6 → ℝ} {T N Q : ℝ}

theorem fusion_phase (f : L ≤ F)
    (a : Source q T P.loss P.A N Q
      (Mild.reaction P ((Sensors.radial _ b.box F hi).theta A)))
    (j : Truncated L X)
    (h : ∀ᵐ z, Box (b.P.A+10*b.N) (atPoint X z) ∧ Ceiling fuels P.A (atPoint X z)) (t : ℝ) :
    ∀ᵐ z : Space, ∀ᵐ y ∂Species.μ,
      Angular.collision a t (erase X) (z,y) = fusion A P (atPoint X z) y := by
  let m := Sensors.radial _ b.box F hi
  filter_upwards [h,erase_cell X,Measure.ae_ae_of_ae_prod j,
    RelFiber.curry_ae ENNReal.one_ne_top X,RelFiber.curry_ae ENNReal.one_ne_top (erase X),
    RelFiber.lift_ae ENNReal.one_ne_top a.joint a.lip a.zero t (erase X),
    Measure.ae_ae_of_ae_prod (collision_ae a t (erase X))] with z u g v w i l c
  have k : ∀ᵐ y ∂Species.μ, m.v.χ y.2 * atPoint X z y = atPoint X z y := by
    filter_upwards [v,w] with y p r
    change atPoint X z y = X (z,y) at r
    rw [r]
    by_cases s : y.2 ∈ closedBall (0:Space) L
    · have h : m.v.χ y.2 = 1 :=
        Transfer.Window.outer_plateau _ b.box F y.2 ((mem_closedBall_zero_iff.mp s).trans f)
      rw [h,one_mul]
    rw [p s,mul_zero]
  filter_upwards [i,l,c,fusion_cell (a:=A) (m:=m) g u.1 u.2 k t] with y i l c h
  change atPoint (erase X) z y = erase X (z,y) at i
  change Mild.reaction P (m.theta A) t (atPoint (erase X) z) y = a.spatial t (erase X) (z,y) at l
  rw [c,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← l,← i]
  exact h

theorem Controlled.fusion (c : Controlled d L hi) (h : Chamber d L hi)
    (f : L ≤ F) (y : Isotropic d L hi Y)
    (p : s ∈ Ioo (0:ℝ) 10) (e : 0 < η) :
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc s (10:ℝ),
      ∃ U : Total, ⇑U =ᵐ[Species.ν] ⇑(Y t) ∧
      ∃ A B : Species.Phase → ℝ, Bound (A - B) η ∧
        ∀ᵐ z, ∀ᵐ w ∂Species.μ,
          fusion v.a.p b.P (r.cells t z) w = A (z,w) ∧
          fusion v.a.p b.P (atPoint U z) w = B (z,w) := by
  obtain ⟨n⟩ := b.source F hi
  let m := Sensors.radial _ b.box F hi
  let q := Spatial.chargeUnit ε
  obtain ⟨N,Q,⟨l⟩⟩ := reaction_term b.P (m.theta v.a.p) q
  let a := l.source n.safe.start 10 (le_refl Q)
  obtain ⟨C,j,k⟩ := Angular.cost (q:=charges q) (T:=10) (ρ:=b.P.loss) (M:=b.P.A)
    (N:=N) (P:=Q) (Lift.collision L b.P (m.theta v.a.p))
  let δ := η/(C+1)
  have w : 0 < δ := by unfold δ; positivity
  have e₀ : C*δ+δ = η := by rw [← add_one_mul]; exact mul_div_cancel₀ η (by positivity)

  obtain ⟨H,o,g⟩ := c.slices h y p w
  refine ⟨H,o,?_⟩
  intro α u k₀ K r t ht
  have pt : t ∈ Icc (0:ℝ) 10 := ⟨p.1.le.trans ht.1,ht.2⟩
  obtain ⟨X,U,_,i,b₀,w₀,ex,eu,d⟩ := g α u k₀ r t ht
  have v₁ := k a t _ _ (erase_mem i) (erase_mem ((Lp.memLp _).ae_eq ex.symm))
    (erase_truncated b₀) (erase_truncated eu)
  refine ⟨U,ex,_,_,v₁.mono ((mul_le_mul_of_nonneg_left d.le j).trans (by linarith)),?_⟩
  have mX := fusion_phase (hi:=hi) (b:=b) f a b₀ (w₀.mono (fun z j => by
    rw [j]; exact ⟨r.traces.box t z,r.traces.fuel t z⟩)) t
  have mU := fusion_phase (hi:=hi) (b:=b) f a eu ((h.eligible y pt ex eu).mono
    (fun z j => ⟨j.1.mono (add_le_add_right (mul_le_mul_of_nonneg_right pt.2 n.safe.growth) _),
      j.2.1⟩)) t
  filter_upwards [mX,mU,w₀] with z i j k
  rw [k] at i
  filter_upwards [i,j] with y d e
  exact ⟨d.symm,e.symm⟩

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
