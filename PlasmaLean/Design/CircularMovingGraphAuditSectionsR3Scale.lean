/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSectionsR3Phase
public import PlasmaLean.Design.CircularRotatingSections

/-! # A common chart and a finite-regularity input at every sufficiently small scale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace SectionAudit
open Metric

variable {p : Poly} {F : Flow p (2*π)} {A B τ : ℝ}

/-- Work past both edges of the closed annulus, including all its images. -/
structure Wide (F : Flow p (2*π)) (A B τ s : ℝ)
    (e : OpenPartialHomeomorph Plane Plane) (E : Plane → Plane) : Prop where
  small : SmallError 2 |τ| (1/2) 6 E
  tiny : s^2 * |τ| < 1/4
  rep : F.Represents e A B s (1/2) 6 (twistStep τ s E)
  inverse : ∀ x : Plane, x.2 ∈ Icc (1/2:ℝ) 6 →
    AnalyticAt ℝ (e.symm : Plane → Plane) (s • polarPoint A B x)
  regular : ∀ x : Plane, x.2 ∈ Icc (1/2:ℝ) 6 →
    RegularLaunch F e (e.symm (s • polarPoint A B x))

theorem room : Icc (1:ℝ) 5 ⊆ Ioo (1/2:ℝ) 6 := Icc_subset_Ioo (by norm_num) (by norm_num)
theorem room' : Icc (1:ℝ) 5 ⊆ Icc (1/2:ℝ) 6 := room.trans Ioo_subset_Icc_self

theorem restrict_error {n : ℕ} {ε : ℝ} {E : Plane → Plane}
    (h : SmallError n ε (1/2) 6 E) : SmallError n ε 1 5 E :=
  ⟨h.1,fun x hx => h.2 x ⟨hx.1,room' hx.2⟩⟩

private theorem shrinking (a : 0 < A) (b : 0 < B) {U : Set Plane} (o : U ∈ 𝓝 0) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ x : Plane, x.2 ∈ Icc (1/2:ℝ) 6 → s • polarPoint A B x ∈ U := by
  obtain ⟨d,pd,k⟩ := Metric.mem_nhds_iff.mp o
  have m : ∀ᶠ s in 𝓝 (0:ℝ), ‖s‖ * (3*(A+B)) < d :=
    (continuous_id.norm.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using pd))
  filter_upwards [m.filter_mono nhdsWithin_le_nhds] with s h x hx
  apply k
  rw [Metric.mem_ball,dist_zero_right,norm_smul]
  apply lt_of_le_of_lt _ h
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [polarPoint,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [hx.2]⟩) _
    (norm_nonneg _) (by norm_num)
  simp only [ellipse,ellipseX,ellipseY,Prod.norm_def,Real.norm_eq_abs,abs_mul,abs_neg,
    abs_of_pos a,abs_of_pos b,max_le_iff]
  constructor <;> nlinarith [abs_cos_le_one x.1,abs_sin_le_one x.1]

/-- The chart is fixed before the scale is selected. We retain control of
the full closed action strip and of the launches on all the bounded disks. -/
structure Chart (F : Flow p (2*π)) (A B τ : ℝ)
    (e : OpenPartialHomeomorph Plane Plane) (E : ℝ → Plane → Plane) : Prop where
  source : 0 ∈ e.source
  origin : e 0 = 0
  linear : HasStrictFDerivAt (e : Plane → Plane) (ContinuousLinearMap.id ℝ Plane) 0
  analytic : AnalyticAt ℝ (e : Plane → Plane) 0
  small : ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ s : ℝ in 𝓝[≠] 0,
    SmallError n ε 1 5 (E s)
  ready : ∀ᶠ s : ℝ in 𝓝[≠] 0, NearShift τ s ∧
    (∃ r, GoodFrequency τ s r) ∧ Wide F A B τ s e (E s) ∧
    (∃ (Z : ℝ → Plane) (l : SectionLift F A B τ s Z), l.e = e ∧ l.E = E s)

theorem uniform (h : F.MagneticTwist A B τ)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega)
    (ht : τ ≠ 0) :
    ∃ e E, Chart F A B τ e E := by
  obtain ⟨n,ε,he,solve⟩ := (correction_problem ht).step.graph_circle
  obtain ⟨e,E,src,h0,d,ae,inv,all⟩ := h.small_twist_smooth hh hp hA hB ha hb hd (l:=1/2) (by norm_num) 6
  have rt : Tendsto F.returnMap (𝓝 0) (𝓝 0) := by
    have fix : F.returnMap 0 = 0 := F.zero _ ⟨neg_le_self (by positivity),le_rfl⟩
    simpa only [fix] using (F.return_smooth hh hp 1).continuousAt.tendsto
  have extra : ∀ᶠ y in 𝓝 0, RegularLaunch F e y := by
    have rad : {z : Plane | 0 < 1+z.1} ∈ 𝓝 0 :=
      (isOpen_lt continuous_const (continuous_const.add continuous_fst)).mem_nhds (by simp)
    have pos : ∀ᶠ y in 𝓝 (0:Plane), 0 < weight p y :=
      ((weight_cont hh).continuousAt rad).eventually (lt_mem_nhds (by rw [weight_axis hp]; norm_num))
    filter_upwards [rt.eventually ae.eventually_analyticAt,ae.eventually_analyticAt,
      pos,F.weighted_det hh hp,F.solution.eventually_nhds] with y ar ay py det sol
    exact ⟨ar,ay,py,det.2,sol⟩
  refine ⟨e,E,src,h0,d,ae,fun n ε hε => (all n ε hε).mono fun _ k => restrict_error k.1,?_⟩
  have tgt : (0:Plane) ∈ e.target := h0 ▸ e.map_source src
  have iz : e.symm 0 = 0 := by simpa only [h0] using e.left_inv src
  have c : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    simpa only [iz] using (e.continuousAt_symm tgt).tendsto
  have small := shrinking hA hB (inter_mem inv (c extra))
  have tiny : ∀ᶠ s : ℝ in 𝓝 0, s^2 * |τ| < 1/4 :=
    (show Continuous (fun s : ℝ => s^2 * |τ|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  filter_upwards [twist_near (τ:=τ),good_frequency ht,solve,small,all n ε he,
    all 2 |τ| (abs_pos.mpr ht),tiny.filter_mono nhdsWithin_le_nhds]
    with s near freq solver whole prelim cert tiny
  obtain ⟨sm,rep,hit⟩ := cert
  have wide : Wide F A B τ s e (E s) :=
    ⟨sm,tiny,rep,fun x hx => (whole x hx).1,fun x hx => (whole x hx).2⟩
  let Z := fun t : ℝ => e.symm (s • polarPoint A B (t,2))
  let l : SectionLift F A B τ s Z :=
    ⟨e,E s,restrict_error sm,(fun x hx => rep x (room' hx)),
      (fun f cf pf b => hit f cf pf (fun t => room' (b t))),
      (fun x hx => wide.inverse x (room' hx)),(fun x hx => wide.regular x (room' hx)),
      id,fun _ => 2,continuous_id,continuous_const,fun _ => rfl,
      fun _ => ⟨by norm_num,by norm_num⟩,fun _ => rfl,
      fun r hf => solver r hf _ (restrict_error prelim.1)⟩
  exact ⟨near,freq,wide,Z,l,rfl,rfl⟩

end SectionAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
