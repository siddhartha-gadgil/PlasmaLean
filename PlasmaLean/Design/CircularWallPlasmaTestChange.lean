/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPlasmaTestRate

/-! # First variation of a closed pairing in a moving plasma region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open Filter Topology Metric

open scoped ComplexConjugate

open MeasureTheory


private def testPotential (F : Space → Space) (φ : Space → Space) (x : Space) : ℝ :=
  ∫ t in (0:ℝ)..1, inner ℝ (F (x + t • (φ x - x))) (φ x - x)

private theorem testPotential_near {D : Set Space} (cp : IsCompact D)
    {Φ : ℝ → Space ≃ₜ Space} (h : SmoothPath Φ) {F : Space → Space} (test : ClosedTest D F) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ x ∈ D, ContDiffAt ℝ 1 (testPotential F (Φ s)) x ∧
      ∀ v, fderiv ℝ (testPotential F (Φ s)) x v =
        inner ℝ (F (Φ s x)) (fderiv ℝ (Φ s) x v) - inner ℝ (F x) v := by
  let S := {p : ℝ × Space | ContDiffAt ℝ 1 (testPotential F (Φ p.1)) p.2 ∧
      ∀ v, fderiv ℝ (testPotential F (Φ p.1)) p.2 v =
        inner ℝ (F (Φ p.1 p.2)) (fderiv ℝ (Φ p.1) p.2 v) - inner ℝ (F p.2) v}
  suffices ∀ x ∈ D, (0,x) ∈ interior S by
    filter_upwards [uniform_on_shell cp isOpen_interior this] with s hs x hx
    exact interior_subset (hs x hx)
  intro x hx
  obtain ⟨f,hf⟩ := test.local_form x hx
  obtain ⟨U,op,inc,cf,_⟩ := test
  obtain ⟨r,pr,br⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hf (op.mem_nhds (inc hx)))
  have smooth (y) (hy : y ∈ ball x r) : ContDiffAt ℝ 1 f y := by
    rw [show (1 : WithTop ℕ∞) = ↑(0:ℕ) + 1 by norm_num,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun z => innerSL ℝ (F z),⟨ball x r,isOpen_ball.mem_nhds hy,?_⟩,?_⟩
    · intro z hz
      have a := (br hz).1
      have e : fderiv ℝ f z = innerSL ℝ (F z) := ContinuousLinearMap.ext fun v => (a v).1
      dsimp only
      rw [← e]
      exact (a 0).2.hasFDerivAt
    · simpa [Function.comp_def] using ((innerSL ℝ (E := Space)).contDiff.contDiffAt.comp y
        (cf.contDiffAt (op.mem_nhds (br hy).2))).of_le (by norm_num : ↑(0:ℕ) ≤ (1 : WithTop ℕ∞))
  have calcP (φ : Space → Space) (y) (hy : y ∈ ball x r) (hφ : φ y ∈ ball x r) :
      testPotential F φ y = f (φ y) - f y := by
    let l := fun t : ℝ => y + t • (φ y - y)
    have mem (t) (ht : t ∈ Icc (0:ℝ) 1) : l t ∈ ball x r := by
      have m := (convex_ball x r) hy hφ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      rw [show l t = (1-t) • y + t • φ y by
        unfold l
        rw [smul_sub,sub_smul,one_smul]
        abel]
      exact m
    have dl (t) (ht : t ∈ Icc (0:ℝ) 1) :
        HasDerivAt (f ∘ l) (inner ℝ (F (l t)) (φ y - y)) t := by
      have d : HasDerivAt l (φ y - y) t := by
        simpa [l] using ((hasDerivAt_id' t).smul_const (φ y - y)).const_add y
      have a := (br (mem t ht)).1 (φ y - y)
      rw [← a.1]
      exact a.2.hasFDerivAt.comp_hasDerivAt t d
    have cl : Continuous l := by unfold l; fun_prop
    have ci : ContinuousOn (fun t => inner ℝ (F (l t)) (φ y - y)) (Icc (0:ℝ) 1) :=
      (cf.continuousOn.comp cl.continuousOn (fun t ht => (br (mem t ht)).2)).inner continuousOn_const
    rw [← uIcc_of_le zero_le_one] at dl ci
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt dl ci.intervalIntegrable
    simpa [testPotential,l] using e
  apply mem_interior_iff_mem_nhds.mpr
  have c : ContinuousAt (fun p : ℝ × Space => Φ p.1 p.2) (0,x) := h.forward.continuous.continuousAt
  filter_upwards [c.eventually (ball_mem_nhds (Φ 0 x) pr),
    (continuousAt_snd (p := ((0:ℝ),x))).eventually (ball_mem_nhds x pr)] with p hp hy
  rw [h.start] at hp
  obtain ⟨s,y⟩ := p
  have eq : testPotential F (Φ s) =ᶠ[𝓝 y] f ∘ (Φ s) - f := by
    filter_upwards [isOpen_ball.mem_nhds hy,
      (Φ s).continuous.continuousAt.eventually (isOpen_ball.mem_nhds hp)] with z hz hm
    exact calcP _ z hz hm
  refine ⟨(((smooth _ hp).comp y (h.reg s).contDiffAt).sub (smooth _ hy)).congr_of_eventuallyEq eq,?_⟩
  intro v
  have a := (br hp).1 (fderiv ℝ (Φ s) y v)
  have b := (br hy).1 v
  have d := (a.2.hasFDerivAt.comp y ((h.reg s).differentiable one_ne_zero y).hasFDerivAt).sub
    b.2.hasFDerivAt
  rw [eq.fderiv_eq,d.fderiv,sub_apply,ContinuousLinearMap.comp_apply,a.1,b.1]

variable {Φ : ℝ → Space ≃ₜ Space} {D U : Set Space} {Y F : Space → Space}

theorem plasma_test_identity (h : SmoothPath Φ) (md : MeasurableSet D)
    (cp : IsCompact (closure D)) (vac : VacuumField U Y) (sub : closure D ⊆ U)
    (test : ClosedTest (closure D) F) (no : NoThrough D (closure D) Y) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ),
      (∫ x in D, jacPath Φ s x * inner ℝ (fieldPath Φ Y s x) (F (Φ s x))) =
        (∫ x in D, inner ℝ (Y x) (F x)) - ∫ x in Φ s '' D, inner ℝ (Y x) (F x) := by
  have law := testPotential_near cp h test
  obtain ⟨V,op,inc,cf,_⟩ := test
  have near := uniform_on_shell cp ((vac.isOpen.inter op).preimage h.forward.continuous)
    (fun x hx => by simpa [h.start] using And.intro (sub hx) (inc hx))
  filter_upwards [law,near] with s hs hm
  let G := fun x => inner ℝ (Y x) (F x)
  let H := fun x => inner ℝ (F (Φ s x)) (fderiv ℝ (Φ s) x (Y x))
  have cy := vac.contDiffOn.continuousOn.mono sub
  have d := ((h.reg s).continuous_fderiv one_ne_zero).continuousOn (s := closure D)
  have cF := cf.continuousOn.comp (Φ s).continuous.continuousOn
    (show MapsTo (Φ s) (closure D) V from fun x hx => (hm x hx).2)
  have int {f : Space → ℝ} (c : ContinuousOn f (closure D)) : IntegrableOn f D :=
    (c.integrableOn_compact cp).mono_set subset_closure
  have ig := int (show ContinuousOn G (closure D) from cy.inner (cf.continuousOn.mono inc))
  have ih := int (show ContinuousOn H (closure D) from cF.inner (d.clm_apply cy))
  have eq : (∫ x in D, H x) = ∫ x in D, G x := by
    apply sub_eq_zero.mp
    rw [← integral_sub ih ig]
    refine Eq.trans ?_ (no _ (fun x hx => (hs x hx).1))
    apply setIntegral_congr_fun md
    intro x hx
    dsimp only [H,G]
    rw [(hs x (subset_closure hx)).2,real_inner_comm (Y x)]
  have cY := vac.contDiffOn.continuousOn.comp (Φ s).continuous.continuousOn
    (show MapsTo (Φ s) (closure D) U from fun x hx => (hm x hx).1)
  have ij := int (show ContinuousOn (fun x => |(fderiv ℝ (Φ s) x).det| • G (Φ s x)) (closure D)
    from (ContinuousLinearMap.continuous_det.comp_continuousOn d).abs.smul (cY.inner cF))
  change _ = (∫ x in D, G x) - ∫ x in Φ s '' D, G x
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume md
    (fun x _ => ((h.reg s).differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
    (Φ s).injective.injOn,← eq,← integral_sub ih ij]
  apply setIntegral_congr_fun md
  intro x hx
  dsimp only [fieldPath,jacPath,G,H]
  rw [inner_sub_left,mul_sub,← real_inner_smul_left,
    push_law Y (fun y _ => h.nz s y) x hx,real_inner_comm,smul_eq_mul]

theorem plasma_test_change (h : SmoothPath Φ) (md : MeasurableSet D)
    (cp : IsCompact (closure D)) (vac : VacuumField U Y) (sub : closure D ⊆ U)
    (test : ClosedTest (closure D) F) (no : NoThrough D (closure D) Y) :
    Tendsto (fun s => ((∫ x in D, inner ℝ (Y x) (F x)) -
      ∫ x in Φ s '' D, inner ℝ (Y x) (F x))/s) (𝓝[≠] (0:ℝ))
      (𝓝 (∫ x in D, inner ℝ (deriv (fun t => fieldPath Φ Y t x) 0) (F x))) := by
  apply (plasma_test_rate h md cp vac sub test).congr'
  filter_upwards [plasma_test_identity h md cp vac sub test no] with s hs
  rw [hs]

end PlasmaLean.Circular.Construction.Flow.Persist
