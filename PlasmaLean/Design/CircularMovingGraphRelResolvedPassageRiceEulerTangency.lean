/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerDevice
public import PlasmaLean.Design.CircularMovingGraphRelResolvedContactLayer
public import PlasmaLean.Design.CircularMovingGraphRelResolvedContactTorus

/-! # Bulinskaya estimate for any vanishing transverse velocity -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t : ℝ} {f : ℝ → Space} {v₀ : Space}

/-- An intrinsic test independent of the surface chart. A velocity is
tangent when it is the velocity of some differentiable curve in the
frontier through the same point. -/
def Tangent (A : Set Space) (t : ℝ) (x v : Space) :=
  ∃ g : ℝ → Space, g t = x ∧ HasDerivAt g v t ∧ ∀ᶠ s in 𝓝 t, g s ∈ frontier A

/-- Tangencies include zero-speed sign changes and touches from either
side, on the open active lifetime. -/
def critical (A : Set Space) : Set Kinetic.Book :=
  {z | ∃ t ∈ Ioo (0:ℝ) 10, t ∈ Ioo (z first).1 (z last).1 ∧
    ∃ v, HasDerivAt (particlePosition z) v t ∧ Tangent A t (particlePosition z t) v}

open Grazing

theorem critical_dwell (l : z ∈ critical A) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ENNReal.ofReal δ ≤ dwell (thickening (ε*δ) (frontier A)) z := by
  obtain ⟨t,h,j,v,c,g,r,d,b⟩ := l
  have q := (c.sub d).isLittleO.def e
  simp only [Pi.sub_apply,r,sub_self,smul_zero,sub_zero] at q
  have w : ∀ᶠ s in 𝓝 t, s ∈ Icc (z first).1 (z last).1 ∩ I :=
    inter_mem (Icc_mem_nhds j.1 j.2) (Icc_mem_nhds h.1 h.2)
  obtain ⟨ρ,u,v⟩ := Metric.mem_nhds_iff.mp (w.and (b.and q))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds u)] with δ (l : δ < ρ)
  have x (s : ℝ) (i : s ∈ Ioc (t-δ) t) : dist s t < δ := by
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr i.2)]
    linarith only [i.1]
  have n (s : ℝ) (i : s ∈ Ioc (t-δ) t) := v (mem_ball.mpr ((x s i).trans l))
  have m (s : ℝ) (i : s ∈ Ioc (t-δ) t) : particlePosition z s ∈ thickening (ε*δ) (frontier A) := by
    refine mem_thickening_iff.mpr ⟨g s,(n s i).2.1,?_⟩
    rw [dist_eq_norm]
    exact (n s i).2.2.trans_lt (mul_lt_mul_of_pos_left (by rw [← dist_eq_norm]; exact x s i) e)
  have range : Ioc (t-δ) t ⊆ Icc (z first).1 (z last).1 ∩ I := fun s i => (n s i).1
  refine le_trans ?_ (lintegral_mono_set range
    (f:=fun s => visits (thickening (ε*δ) (frontier A)) (travel z s)))
  rw [show ENNReal.ofReal δ = ∫⁻ _ in Ioc (t-δ) t, (1:ℝ≥0∞) by simp [Real.volume_Ioc] ]
  apply setLIntegral_mono' measurableSet_Ioc
  intro s j
  rw [Grazing.visits,← particlePosition,ite_eq_left (m s j)]

/-- A linear bound on expected occupation of thin strips excludes
tangencies of all kinds, including touches from outside. The bound holds
for outer measure, so a contact-time selection is unnecessary. -/
theorem critical_null {K : ℝ}
    (h : ∀ᶠ δ in 𝓝[>] (0:ℝ), (∫⁻ z, dwell (thickening δ (frontier A)) z ∂P)
      ≤ ENNReal.ofReal (K*δ)) :
    P (critical A) = 0 := by
  have b : Tendsto (fun ε : ℝ => ENNReal.ofReal (K*ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds (x:=K) |>.mul
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)))
  refine le_antisymm (ge_of_tendsto b ?_) zero_le
  filter_upwards [self_mem_nhdsWithin] with ε (e : 0 < ε)
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have pd (n : ℕ) : 0 < d n := by unfold d; positivity
  have l : Tendsto d atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall pd⟩
  have t : Tendsto (fun n => ε*d n) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero]
      using (tendsto_const_nhds (x:=ε)).mul (tendsto_nhdsWithin_iff.mp l).1,
      Eventually.of_forall fun n => mul_pos e (pd n)⟩
  let f := fun (n : ℕ) z =>
    dwell (thickening (ε*d n) (frontier A)) z * (ENNReal.ofReal (d n))⁻¹
  have q (n : ℕ) := ENNReal.ofReal_ne_zero_iff.mpr (pd n)
  apply SurfaceExit.event_bound (f:=f)
    (fun _ => (dwell_meas isOpen_thickening.measurableSet).mul measurable_const)
  · filter_upwards with z m
    filter_upwards [l.eventually (critical_dwell m e)] with n j
    exact (ENNReal.mul_inv_cancel (q n) ENNReal.ofReal_ne_top).symm.trans_le
      (mul_le_mul_left j _)
  filter_upwards [t.eventually h] with n j
  unfold f
  rw [lintegral_mul_const _ (dwell_meas isOpen_thickening.measurableSet)]
  rw [← mul_assoc,ENNReal.ofReal_mul' (pd n).le] at j
  exact (mul_le_mul_left j _).trans_eq (ENNReal.mul_inv_cancel_right (q n) ENNReal.ofReal_ne_top)

theorem no_tangencies (r : Measurement d) (h : d.Preserved y r.cells)
    (a : Cuts.Regular A) (q : closure A ⊆ protectedSI v W w Λ)
    (p : Process D r.system i P) : ∀ᵐ z ∂P, z ∉ critical A := by
  obtain ⟨K,b⟩ := r.layer_bound h a q p
  simpa only [ae_iff,not_not] using! critical_null b

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
