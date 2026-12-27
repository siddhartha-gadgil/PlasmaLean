/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallLoadActions

/-! # Wall estimates for independent continuous normal heights -/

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


open PhaseData
namespace CurvedFace

structure LoadAnnulus (j i : CurvedFace) (Φ Ψ : Plane → ℝ) (L E : ℝ) : Prop where
  path : Continuous Φ
  far : Continuous Ψ
  pos : 0 < L
  nonneg : 0 ≤ E
  flux : ∀ A, ClosedTest (closure (middleDomain j i)) A →
    (j.loadResponse Φ L A - i.loadInnerResponse Ψ L A)^2 ≤
      (E*L^2/(((2*π)⁻¹)^2)) * (∫ x in middleDomain j i, ‖A x‖^2)

theorem loadAnnulus_bound (j i : CurvedFace) {G : Plane → ℂ} {A B : Space → Space}
    (a : ClosedTest (closure (middleDomain j i)) A)
    (b : ClosedTest (closure (middleDomain j i)) B)
    (sub : range j.toTestFace.map ⊆ closure (middleDomain j i))
    (far : range i.toTestFace.map ⊆ closure (middleDomain j i))
    (e : ∀ q, G q = (inner ℝ (j.Y (j.toTestFace.map q)) (A (j.toTestFace.map q)) : ℝ) +
      (inner ℝ (j.Y (j.toTestFace.map q)) (B (j.toTestFace.map q)) : ℝ) * Complex.I) :
    ∃ M : ℝ, 0 < M ∧ ∀ (Φ Ψ : Plane → ℝ) (L E : ℝ),
      LoadAnnulus j i Φ Ψ L E →
      ‖j.loadObserve Φ G‖^2 ≤ 2*((2*π)⁻¹)^2 *
        ((∫ x in middleDomain j i, ‖A x‖^2) + (∫ x in middleDomain j i, ‖B x‖^2)) * E +
        M * i.loadMass Ψ := by
  let D := middleDomain j i
  let I := fun F : Space → Space => ∫ x in D, ‖F x‖^2
  let c := ((2*π)⁻¹)^2
  have pc : 0 < c := by unfold c; positivity
  have scalar (F : Space → Space) (t : ClosedTest (closure D) F) :
      ClosedTest (range j.toTestFace.map) F ∧ ∃ H : ℝ, 0 < H ∧
      ∀ (Φ Ψ : Plane → ℝ) (L E : ℝ), LoadAnnulus j i Φ Ψ L E →
        c^2 * (j.loadResponse Φ L F)^2 ≤ L^2 * (2*c*I F*E + 2*c^2*H*i.loadMass Ψ) := by
    obtain ⟨U,op,inc,cf,curl⟩ := t
    obtain ⟨H,ph,farField⟩ := i.loadFar_bound (A := F)
      (cf.continuousOn.comp_continuous i.ak.continuous (fun q => inc (far (mem_range_self q))))
    refine ⟨⟨U,op,sub.trans inc,cf,curl⟩,H,ph,?_⟩
    intro Φ Ψ L E m
    have test : ClosedTest (closure D) F := ⟨U,op,inc,cf,curl⟩
    let K := E*L^2/c
    have bd : (j.loadResponse Φ L F - i.loadInnerResponse Ψ L F)^2 ≤ K * I F := m.flux F test
    have inner : (i.loadInnerResponse Ψ L F)^2 ≤ L^2 * H * i.loadMass Ψ := farField Ψ m.far L
    have both : (j.loadResponse Φ L F)^2 ≤ 2*(K*I F + L^2*H*i.loadMass Ψ) := by
      nlinarith [sq_nonneg (j.loadResponse Φ L F - 2*i.loadInnerResponse Ψ L F)]
    have cost : c*K ≤ E*L^2 := by rw [show K = E*L^2/c from rfl, mul_div_cancel₀ _ pc.ne']
    have pos : 0 ≤ I F := integral_nonneg (fun x => sq_nonneg _)
    apply (mul_le_mul_of_nonneg_left both (sq_nonneg c)).trans
    linarith only [mul_le_mul_of_nonneg_left cost (mul_nonneg pc.le pos)]
  obtain ⟨ta,H,ph,fa⟩ := scalar A a
  obtain ⟨tb,K,pk,fb⟩ := scalar B b
  refine ⟨2*c^2*(H+K),by positivity,?_⟩
  intro Φ Ψ L E m
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos m.pos)
  rw [j.loadComplex_action m.path ta tb e L,mul_add]
  exact (add_le_add (fa Φ Ψ L E m) (fb Φ Ψ L E m)).trans_eq (by unfold I D c; ring)

theorem loadAnnulus_cross (j : CurvedFace) (oj : j.Outward (core j.R j.z)) :
    ∃ (V : Set Space) (C r : ℝ), IsOpen V ∧ range j.toTestFace.map ⊆ V ∧ 0 < C ∧ 0 < r ∧
    ∀ i : CurvedFace, range j.toTestFace.map ⊆ closure (middleDomain j i) →
      range i.toTestFace.map ⊆ closure (middleDomain j i) → closure (middleDomain j i) ⊆ V →
    ∃ b : ClockFace.Loss, ∀ (Φ Ψ : Plane → ℝ) (L E : ℝ), LoadAnnulus j i Φ Ψ L E →
      j.loadCrossTest Φ C E r (i.loadMass Ψ) b := by
  obtain ⟨d,B,pd,pb,probe⟩ := j.probe_cost
  obtain ⟨a,pa,side⟩ := oj
  let r := min (a/2) (d/2)
  have pr : 0 < r := lt_min (half_pos pa) (half_pos pd)
  let V := interior (j.tube '' (Ioo (-r) r ×ˢ univ))
  let c := 2*((2*π)⁻¹)^2
  have pc : 0 < c := by unfold c; positivity
  refine ⟨V,c*(B+B),r,isOpen_interior,?_,by positivity,pr,?_⟩
  · rintro _ ⟨q,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (j.tube_neighbourhood pr q)
  intro i sub far near
  have cover : middleDomain j i ⊆ j.tube '' cutBox r := by
    intro x hx
    obtain ⟨⟨t,q⟩,⟨ht,_⟩,e⟩ := interior_subset (near (subset_closure hx))
    change t ∈ Ioo (-r) r at ht
    have p : 0 ≤ t := by
      by_contra! neg
      have z := (side (-t) ⟨neg_pos.mpr neg,(neg_lt.mp ht.1).trans
        ((min_le_left _ _).trans_lt (half_lt_self pa))⟩ q).1
      rw [neg_neg,e] at z
      exact hx.2 z
    obtain ⟨u,hu,eq⟩ := j.tube_cell t q
    exact ⟨(t,u),⟨⟨p,ht.2.le⟩,hu⟩,eq.trans e⟩
  let W : Plane → Plane := fun q => j.speed q • (j.ω,1)
  have aux (F : ℝ → Plane → ℂ) : ∃ M : ℝ,
      AnalyticOnNhd ℝ (Function.uncurry F) univ → (∀ t, FacePeriodic (F t)) →
      ∀ (Φ Ψ : Plane → ℝ) (L E : ℝ), LoadAnnulus j i Φ Ψ L E →
      ‖j.loadObserve Φ (faceDir W (F 0))‖^2 ≤ c*(B+B) * (E * (∫ t in (0:ℝ)..r, cylinderFirst F t)) +
        M * i.loadMass Ψ := by
    by_cases good : AnalyticOnNhd ℝ (Function.uncurry F) univ ∧ ∀ t, FacePeriodic (F t)
    swap
    · exact ⟨0,fun x y => (good ⟨x,y⟩).elim⟩
    have get := probe r pr ((min_le_right _ _).trans_lt (half_lt_self pd))
      _ cover F good.1.contDiff good.2
    obtain ⟨A,ta,ea,xa⟩ := get Complex.reCLM
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by simpa using Complex.abs_re_le_norm z))
    obtain ⟨G,tg,eg,xg⟩ := get Complex.imCLM
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by simpa using Complex.abs_im_le_norm z))
    have match' (q) : faceDir W (F 0) q =
        (inner ℝ (j.Y (j.toTestFace.map q)) (A (j.toTestFace.map q)) : ℝ) +
        (inner ℝ (j.Y (j.toTestFace.map q)) (G (j.toTestFace.map q)) : ℝ) * Complex.I := by
      rw [← j.vel q,ea,eg]
      exact (Complex.re_add_im _).symm
    obtain ⟨M,_,bound⟩ := j.loadAnnulus_bound i (test_restrict ta _) (test_restrict tg _) sub far match'
    refine ⟨M,?_⟩
    intro _ _ Φ Ψ L E m
    apply (bound Φ Ψ L E m).trans
    apply add_le_add_left
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add xa xg) pc.le) m.nonneg)
    exact le_of_eq (by ring)
  choose b hb using aux
  refine ⟨b,?_⟩
  intro Φ Ψ L E m U du F af per
  have eq : U = W := funext fun q => j.emb.immersion q ((du q).trans (j.vel q).symm)
  rw [eq]
  exact hb F af per Φ Ψ L E m

private theorem loadAnnulus_one (j : CurvedFace) {G : Plane → ℂ} (g : j.Detects G)
    {η : ℝ} (pη : 0 < η) :
    ∃ V : Set Space, IsOpen V ∧ range j.toTestFace.map ⊆ V ∧
    ∀ i : CurvedFace, range j.toTestFace.map ⊆ closure (middleDomain j i) →
      range i.toTestFace.map ⊆ closure (middleDomain j i) → IsCompact (closure (middleDomain j i)) →
      closure (middleDomain j i) ⊆ V →
      ∃ δ : ℝ, 0 < δ ∧ ∀ (Φ Ψ : Plane → ℝ) (L E : ℝ), LoadAnnulus j i Φ Ψ L E →
        i.loadMass Ψ ≤ δ*E → ‖j.loadObserve Φ G‖^2 ≤ η*E := by
  obtain ⟨A,B,a,b,e⟩ := g
  let c := ((2*π)⁻¹)^2
  have pc : 0 < c := by unfold c; positivity
  have single (F : Space → Space) (test : ClosedTest (range j.toTestFace.map) F) :
      ∃ V : Set Space, IsOpen V ∧ range j.toTestFace.map ⊆ V ∧
      ∀ D : Set Space, IsCompact (closure D) → closure D ⊆ V →
      ClosedTest (closure D) F ∧ (∫ x in D, ‖F x‖^2) ≤ η/(8*c) := by
    obtain ⟨Ω,op,sub,cf,curl⟩ := test
    obtain ⟨V,ov,sv,inc,bd⟩ := j.small_test op sub cf.continuousOn (by positivity : 0 < η/(8*c))
    refine ⟨V,ov,sv,?_⟩
    intro D cp hd
    have int := ((cf.continuousOn.mono (hd.trans inc)).norm.pow 2).integrableOn_compact
      (μ := volume) cp
    exact ⟨⟨Ω,op,hd.trans inc,cf,curl⟩,(setIntegral_mono_set int
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall subset_closure)).trans
      (bd _ hd cp).le⟩
  obtain ⟨V,ov,sv,va⟩ := single A a
  obtain ⟨W,ow,sw,wb⟩ := single B b
  refine ⟨V ∩ W,ov.inter ow,subset_inter sv sw,?_⟩
  intro i sub far cp hd
  obtain ⟨ta,ia⟩ := va _ cp (hd.trans inter_subset_left)
  obtain ⟨tb,ib⟩ := wb _ cp (hd.trans inter_subset_right)
  obtain ⟨M,pm,bd⟩ := j.loadAnnulus_bound i ta tb sub far e
  refine ⟨η/(2*M),by positivity,?_⟩
  intro Φ Ψ L E m small
  apply (bd Φ Ψ L E m).trans
  apply (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add ia ib) (by positivity : 0 ≤ 2*c)) m.nonneg)
    (mul_le_mul_of_nonneg_left small pm.le)).trans
  exact le_of_eq (by field_simp; ring)

theorem loadAnnulus_low (j : CurvedFace) (S : Finset FaceMode) {η : ℝ} (pη : 0 < η) :
    ∃ V : Set Space, IsOpen V ∧ range j.toTestFace.map ⊆ V ∧
    ∀ i : CurvedFace, range j.toTestFace.map ⊆ closure (middleDomain j i) →
      range i.toTestFace.map ⊆ closure (middleDomain j i) → IsCompact (closure (middleDomain j i)) →
      closure (middleDomain j i) ⊆ V →
      ∃ δ : ℝ, 0 < δ ∧ ∀ (Φ Ψ : Plane → ℝ) (L E : ℝ), LoadAnnulus j i Φ Ψ L E →
        i.loadMass Ψ ≤ δ*E → j.loadSmallModes Φ S (η*E) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨V,op,sub,one⟩ := j.loadAnnulus_one j.speed_form pη
    refine ⟨V,op,sub,?_⟩
    intro i near far cp hd
    obtain ⟨δ,pd,h⟩ := one i near far cp hd
    exact ⟨δ,pd,fun Φ Ψ L E m small => ⟨h Φ Ψ L E m small,by simp⟩⟩
  | @insert k S _ ih =>
    obtain ⟨V,ov,sv,old⟩ := ih
    obtain ⟨W,ow,sw,one⟩ := j.loadAnnulus_one (j.wave_form k) pη
    refine ⟨V ∩ W,ov.inter ow,subset_inter sv sw,?_⟩
    intro i near far cp hd
    obtain ⟨δ,pd,h⟩ := old i near far cp (hd.trans inter_subset_left)
    obtain ⟨d,p,g⟩ := one i near far cp (hd.trans inter_subset_right)
    refine ⟨min δ d,lt_min pd p,?_⟩
    intro Φ Ψ L E m small
    obtain ⟨mean,w⟩ := h Φ Ψ L E m
      (small.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) m.nonneg))
    refine ⟨mean,?_⟩
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact g Φ Ψ L E m (small.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) m.nonneg))
    exact w l hl

theorem loadAnnulus_local (j i : CurvedFace) (oj : j.Outward (core j.R j.z))
    (off : Disjoint (range i.toTestFace.map) (range j.toTestFace.map)) :
    ∃ h B : ℝ, 0 < h ∧ 0 < B ∧ ∀ (Φ Ψ : Plane → ℝ) (L E : ℝ),
    LoadAnnulus j i Φ Ψ L E →
    DensityFlux (j.density (j.loadNormalSpeed Φ)) j.toTestFace.map (j.Y ∘ j.toTestFace.map) B E 0 h := by
  have ck : IsClosed (range i.toTestFace.map) := i.emb.periodicTorus.isCompact_range_torusMap.isClosed
  obtain ⟨h,B,ph,pb,get⟩ := j.outward_cost oj ck off
  let c := ((2*π)⁻¹)^2
  have pc : 0 < c := by unfold c; positivity
  refine ⟨h,2*c*B,ph,by positivity,?_⟩
  intro Φ Ψ L E m U du F a per
  let D := middleDomain j i
  have op (k : CurvedFace) : IsOpen (core k.R k.z) :=
    k.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have md : MeasurableSet D := (op i).measurableSet.diff (op j).measurableSet
  have pr := get D (fun _ h => h.2) md F a.contDiff per
  let I := ∫ r in (0:ℝ)..h, cylinderFirst F r
  have scalar (R : ℂ →L[ℝ] ℝ) (le : ‖R‖ ≤ 1) :
      ∃ A, ClosedTest (range j.toTestFace.map) A ∧
        (∀ q, inner ℝ (j.Y (j.toTestFace.map q)) (A (j.toTestFace.map q)) =
          R (faceDir U (F 0) q)) ∧ (j.loadResponse Φ L A)^2 ≤ (E*L^2/c) * (B * I) := by
    obtain ⟨A,t,z,e,b⟩ := pr R le
    refine ⟨A,test_restrict t _,?_,?_⟩
    · intro q
      have eq := e q (U q)
      rw [du] at eq
      exact eq
    · have bd := m.flux A (test_restrict t _)
      have vanish : i.loadInnerResponse Ψ L A = 0 := by
        have zero (q) := z _ (mem_range_self q)
        simp [loadInnerResponse,loadSurfaceRate,zero]
      rw [vanish,sub_zero] at bd
      have en := m.nonneg
      exact bd.trans (mul_le_mul_of_nonneg_left b (by positivity))
  obtain ⟨A,ta,ea,xa⟩ := scalar Complex.reCLM (ContinuousLinearMap.opNorm_le_bound _
    zero_le_one (fun z => by simpa using Complex.abs_re_le_norm z))
  obtain ⟨B',tb,eb,xb⟩ := scalar Complex.imCLM (ContinuousLinearMap.opNorm_le_bound _
    zero_le_one (fun z => by simpa using Complex.abs_im_le_norm z))
  have eq := j.loadComplex_action m.path (G := faceDir U (F 0)) ta tb
    (fun q => by rw [ea,eb]; exact (Complex.re_add_im _).symm) L
  rw [zero_mul,add_zero]
  rw [show E = c * (E*L^2/c) / L^2 by have := m.pos; field_simp]
  change ‖j.loadObserve Φ (faceDir U (F 0))‖^2 ≤ 2*c*B * (c * (E*L^2/c) / L^2 * I)
  have pl := m.pos
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pl)
  rw [eq]
  apply (mul_le_mul_of_nonneg_left (add_le_add xa xb) (sq_nonneg c)).trans
  exact le_of_eq (by field_simp; ring)


end CurvedFace
end Persist
end PlasmaLean.Circular.Construction.Flow
