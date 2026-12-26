/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSmoothLiftUniform

/-! # Simultaneous damped lifts with a common family of translations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Filter Topology MeasureTheory Real Metric
open CoilControl CoilControl.Newton
open scoped ContDiff fwdDiff


open Frequency CurvedFace Vacuum PolynomialField Axis Harmonic Control Forms Contract

theorem shiftedMotion_add (P : AmbientShift) (U V : Space → Space) (s j : ℕ) :
    shiftedMotion P (U+V) s j = shiftedMotion P U s j + shiftedMotion P V s j := by
  funext y
  exact congrFun (fwdDiff_iter_add (dyStep j)
    (fun t => U (P.move t y)) (fun t => V (P.move t y)) s) 0

private theorem energy_integrable {F : Space → Space} {L : Set Space}
    (cp : IsCompact L) (cf : ContDiff ℝ 1 F) (fixed : ∀ y, y ∉ L → F y = 0) :
    Integrable (fun y => ‖fderiv ℝ F y‖^2 + ‖F y‖^2) := by
  have c : Continuous (fun y => ‖fderiv ℝ F y‖^2 + ‖F y‖^2) :=
    ((cf.continuous_fderiv one_ne_zero).norm.pow 2).add (cf.continuous.norm.pow 2)
  apply c.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact cp ?_)
  intro y hy
  by_contra h
  have e : F =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [cp.isClosed.isOpen_compl.mem_nhds h] with z hz
    exact fixed _ hz
  exact hy (by simp only [e.self_of_nhds,e.fderiv_eq]; simp)

theorem motionEnergy_separated {L M : Set Space} (cl : IsCompact L) (cm : IsCompact M)
    (sep : Disjoint L M) {F G : Space → Space} (cf : ContDiff ℝ 1 F) (cg : ContDiff ℝ 1 G)
    (zf : ∀ y, y ∉ L → F y = 0) (zg : ∀ y, y ∉ M → G y = 0) :
    motionEnergy (F+G) = motionEnergy F + motionEnergy G := by
  unfold motionEnergy
  rw [← integral_add (energy_integrable cl cf zf) (energy_integrable cm cg zg)]
  apply integral_congr_ae
  filter_upwards with y
  rw [fderiv_add (cf.differentiable one_ne_zero _) (cg.differentiable one_ne_zero _)]
  by_cases h : y ∈ L
  · have e : G =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [cm.isClosed.isOpen_compl.mem_nhds (disjoint_left.mp sep h)] with z hz
      exact zg z hz
    simp [e.self_of_nhds,e.fderiv_eq]
  · have e : F =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [cl.isClosed.isOpen_compl.mem_nhds h] with z hz
      exact zf z hz
    simp [e.self_of_nhds,e.fderiv_eq]

namespace CurvedFace

theorem tube_band_mono (i : CurvedFace) {r d : ℝ} (hr : r ≤ d) :
    i.tube '' cellBand r ⊆ i.tube '' cellBand d :=
  image_mono (prod_mono (Icc_subset_Icc (neg_le_neg hr) hr) (Subset.refl _))

/-- Fix the two disjoint graph lifts before choosing velocities. Each pair of
allowed velocities admits a common shift whose own support remains in the same
compact set, and whose shifted displacement satisfies the endpoint estimate. -/
theorem damped_pair_square (i o : CurvedFace) {n m : ℕ} (pm : 1 ≤ m)
    (hs : m + 4 ≤ n+1) (pi : ∀ a b, 0 < i.R a b) (po : ∀ a b, 0 < o.R a b)
    {A : Set Space} (ca : IsClosed A)
    (ai : Disjoint A (range i.toTestFace.map)) (ao : Disjoint A (range o.toTestFace.map))
    (sep : Disjoint (range i.toTestFace.map) (range o.toTestFace.map)) :
    ∃ (D : SurfacePair →ₗ[ℝ] (Space → Space)) (L : Set Space),
      IsCompact L ∧ Disjoint A L ∧ ContDiff ℝ m (fun p : SurfacePair × Space => D p.1 p.2) ∧
      (∀ x y, y ∉ L → D x y = 0) ∧
      (∀ x q, (i.toTestFace.map q + D x (i.toTestFace.map q) = i.chart (synthesis (n+1) x.1) q) ∧
        (o.toTestFace.map q + D x (o.toTestFace.map q) = o.chart (synthesis (n+1) x.2) q)) ∧
      (∀ x y, Disjoint (tsupport (D (x,0))) (tsupport (D (0,y)))) ∧
      (∀ x y, y ∉ range i.toTestFace.map ∪ range o.toTestFace.map → ContDiffAt ℝ ∞ (D x) y) ∧
      ∀ e f : Plane, (∀ k, |angularRate k e| ≤ R k 0) → (∀ k, |angularRate k f| ≤ R k 0) →
      ∃ P : AmbientShift, P.Translates i e ∧ P.Translates o f ∧
        (∀ t y, y ∉ L → P.move t y = y) ∧
        ∀ x, Summable (fun j : ℕ => ((2:ℝ)^j)^(2*n+1) *
          motionEnergy (shiftedMotion P (D x) (n+1) j)) := by
  obtain ⟨d,g,pd,pg,ad,ag,dis,shift⟩ := i.uniform_shift_pair o ca ai ao sep
  obtain ⟨F,a,pa,ha,_,cf,af,zf,fi,sf⟩ := i.damped_band_square pm hs pi ca ai (half_pos pd)
  obtain ⟨G,b,pb,hb,_,cg,ag₁,zg,go,sg⟩ := o.damped_band_square pm hs po ca ao (half_pos pg)
  let L := i.tube '' cellBand d
  let M := o.tube '' cellBand g
  have cl : IsCompact L := (compact_cellBand d).image (i.tube_analytic i.normal_analytic).continuous
  have cm : IsCompact M := (compact_cellBand g).image (o.tube_analytic o.normal_analytic).continuous
  have incl : i.tube '' cellBand (a/2) ⊆ L :=
    i.tube_band_mono ((half_le_self pa.le).trans (ha.le.trans (half_le_self pd.le)))
  have incm : o.tube '' cellBand (b/2) ⊆ M :=
    o.tube_band_mono ((half_le_self pb.le).trans (hb.le.trans (half_le_self pg.le)))
  have fl (x y) (hy : y ∉ L) := zf x y (fun h => hy (incl h))
  have gm (x y) (hy : y ∉ M) := zg x y (fun h => hy (incm h))
  let D : SurfacePair →ₗ[ℝ] (Space → Space) :=
    F.comp (LinearMap.fst _ _ _) + G.comp (LinearMap.snd _ _ _)
  refine ⟨D,L ∪ M,cl.union cm,disjoint_union_right.mpr ⟨ad,ag⟩,?_,?_,?_,?_,?_,?_⟩
  · exact (cf.comp ((contDiff_fst.fst).prodMk contDiff_snd)).add
      (cg.comp ((contDiff_fst.snd).prodMk contDiff_snd))
  · intro x y hy
    change F x.1 y + G x.2 y = _
    rw [fl _ _ (fun h => hy (.inl h)),gm _ _ (fun h => hy (.inr h)),add_zero]
  · intro x q
    have hi := disjoint_left.mp dis (i.face_in_band pd (mem_range_self q))
    have ho := disjoint_right.mp dis (o.face_in_band pg (mem_range_self q))
    simp [D,fl _ _ ho,gm _ _ hi,fi,go,chart,velocity]
  · intro x y
    simp only [D,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.fst_apply,LinearMap.snd_apply,
      map_zero,add_zero,zero_add]
    exact Disjoint.mono (closure_minimal (fun z hz => by
      by_contra h; exact hz (fl x z h)) cl.isClosed)
      (closure_minimal (fun z hz => by by_contra h; exact hz (gm y z h)) cm.isClosed) dis
  · intro x y hy
    exact (af x.1 y (fun m => hy (.inl m))).add (ag₁ x.2 y (fun m => hy (.inr m)))
  intro e f he hf
  obtain ⟨P,on,other,out⟩ := shift e f
  refine ⟨P,?_,?_,out,?_⟩
  · intro t q
    simpa [tube,ray] using on t 0 (by simpa using (half_pos pd).le) q
  · intro t q
    simpa [tube,ray] using other t 0 (by simpa using (half_pos pg).le) q
  have sh t r (hr : |r| ≤ a) := on t r (hr.trans ha.le)
  have sh' t r (hr : |r| ≤ b) := other t r (hr.trans hb.le)
  intro x
  have regF : ContDiff ℝ 1 (F x.1) :=
    (cf.of_le (by exact_mod_cast pm : (1 : WithTop ℕ∞) ≤ m)).comp
      (contDiff_const.prodMk contDiff_id)
  have regG : ContDiff ℝ 1 (G x.2) :=
    (cg.of_le (by exact_mod_cast pm : (1 : WithTop ℕ∞) ≤ m)).comp
      (contDiff_const.prodMk contDiff_id)
  refine ((sf e he P sh x.1).add (sg f hf P sh' x.2)).congr ?_
  intro j
  change _ + _ = _ * motionEnergy (shiftedMotion P (F x.1 + G x.2) _ _)
  rw [shiftedMotion_add,motionEnergy_separated cl cm dis (shiftedMotion_smooth P regF _ _)
    (shiftedMotion_smooth P regG _ _)
    (fun y hy => shiftedMotion_outside i sh (zf x.1) _ _ y (fun h => hy (incl h)))
    (fun y hy => shiftedMotion_outside o sh' (zg x.2) _ _ y (fun h => hy (incm h))),mul_add]

end CurvedFace
end PlasmaLean.Circular.Construction.Flow.Persist
