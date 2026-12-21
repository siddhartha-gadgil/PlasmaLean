/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularExactRotation
public import PlasmaLean.Design.CircularPolarEmbedding
public import PlasmaLean.Design.CircularSectionDirection

/-! # Arbitrarily small magnetic section curves carrying a rigid rotation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology


open CircleEquation
variable {p : Poly} {g : Flow p (2*π)} {A B τ : ℝ}

/-- The uncorrected slope stays away from every integer uniformly
on the good-frequency interval. -/
theorem transform_margin (τ : ℝ) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ r, GoodFrequency τ s r →
      ∀ k : ℤ, 1/3 ≤ |(k:ℝ) - shift τ s r / (2*π)| := by
  have hp : 0 < omega := by unfold omega; positivity
  have lo : 3/2 < omega := by nlinarith [omega_sq]
  have hi : omega < 5/3 := by nlinarith [omega_sq]
  have c : Continuous (fun s : ℝ => s^2 * (|τ| * 4)) := by fun_prop
  have ev : ∀ᶠ s : ℝ in 𝓝 0, s^2 * (|τ| * 4) <
      min (omega-3/2) (5/3-omega) * (2*π) :=
    c.continuousAt.eventually (gt_mem_nhds (by
      simpa using mul_pos (lt_min (sub_pos.mpr lo) (sub_pos.mpr hi)) two_pi_pos))
  filter_upwards [ev.filter_mono nhdsWithin_le_nhds] with s hs r hf k
  have bd : |s^2 * (τ*r)| ≤ s^2 * (|τ| * 4) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg s),abs_of_nonneg (by linarith [hf.1.1] : 0 ≤ r)]
    gcongr
    exact hf.1.2
  obtain ⟨a,b⟩ := abs_lt.mp (bd.trans_lt hs)
  have low : 3/2 < shift τ s r / (2*π) := by
    rw [lt_div_iff₀ two_pi_pos,shift]
    linarith [mul_le_mul_of_nonneg_right (min_le_left (omega-3/2) (5/3-omega)) two_pi_pos.le]
  have high : shift τ s r / (2*π) < 5/3 := by
    rw [div_lt_iff₀ two_pi_pos,shift]
    linarith [mul_le_mul_of_nonneg_right (min_le_right (omega-3/2) (5/3-omega)) two_pi_pos.le]
  rcases le_or_gt k 1 with h|h
  · have u : (k:ℝ) ≤ 1 := by exact_mod_cast h
    linarith [neg_le_abs ((k:ℝ) - shift τ s r / (2*π))]
  · have u : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    linarith [le_abs_self ((k:ℝ) - shift τ s r / (2*π))]

/-- The invariant curves carry an explicit rotation with a divisor bound.
The parametrization is one-to-one modulo its period. -/
def RotatingSections (F : Flow p (2*π)) (τ : ℝ) : Prop :=
  ∀ U ∈ 𝓝 (0:Plane), ∃ K ⊆ U, SectionRegion K ∧
    ∃ (s r : ℝ) (Z : ℝ → Plane), s ≠ 0 ∧ GoodFrequency τ s r ∧
      (∀ k : ℤ, 1/3 ≤ |(k:ℝ) - shift τ s r / (2*π)|) ∧
      ContDiff ℝ 17 Z ∧ Function.Periodic Z (2*π) ∧
      (∀ x y, Z x = Z y → ∃ n : ℤ, x = y + n • (2*π)) ∧
      (∃ H : ℝ → ℝ, Continuous H ∧ (∀ t, H (t+2*π) = H t + 2*π) ∧
        ∀ t, 0 < s*((Z t).1*cos (H t) - (Z t).2*sin (H t))) ∧
      frontier K = range Z ∧ ∀ t, F.returnMap (Z t) = Z (t+shift τ s r)

theorem RotatingSections.invariant (h : g.RotatingSections τ) :
    ∀ U ∈ 𝓝 (0:Plane), ∃ K ⊆ U, SectionRegion K ∧ g.returnMap '' frontier K = frontier K := by
  intro U hu
  obtain ⟨K,sub,hk,s,r,Z,_,_,_,_,_,_,_,fr,rot⟩ := h U hu
  refine ⟨K,sub,hk,?_⟩
  rw [fr]
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨_,(rot t).symm⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨_,⟨t-shift τ s r,rfl⟩,by rw [rot,sub_add_cancel]⟩

def RotatingSectionsWith (F : Flow p (2*π)) (τ : ℝ) (Q : ℝ → ℝ → (ℝ → Plane) → Prop) : Prop :=
  ∀ U ∈ 𝓝 (0:Plane), ∃ K ⊆ U, SectionRegion K ∧
    ∃ (s r : ℝ) (Z : ℝ → Plane), s ≠ 0 ∧ GoodFrequency τ s r ∧
      (∀ k : ℤ, 1/3 ≤ |(k:ℝ) - shift τ s r / (2*π)|) ∧
      ContDiff ℝ 17 Z ∧ Function.Periodic Z (2*π) ∧
      (∀ x y, Z x = Z y → ∃ n : ℤ, x = y + n • (2*π)) ∧
      (∃ H : ℝ → ℝ, Continuous H ∧ (∀ t, H (t+2*π) = H t + 2*π) ∧
        ∀ t, 0 < s*((Z t).1*cos (H t) - (Z t).2*sin (H t))) ∧
      Q s r Z ∧ frontier K = range Z ∧ ∀ t, F.returnMap (Z t) = Z (t+shift τ s r)

def RegularLaunch (F : Flow p (2*π)) (e : OpenPartialHomeomorph Plane Plane) (y : Plane) :=
  AnalyticAt ℝ (e : Plane → Plane) (F.returnMap y) ∧
  AnalyticAt ℝ (e : Plane → Plane) y ∧ 0 < weight p y ∧
  weight p (F.returnMap y) * (fderiv ℝ F.returnMap y).det = weight p y ∧
  ∀ᶠ z in 𝓝 y, F.u z 0 = z ∧ ∀ t ∈ Icc (-(2*π)) (2*π),
    HasDerivAt (F.u z) (speed p t (F.u z t)) t ∧ 0 < 1+(F.u z t).1 ∧
    1/2 < angular t (target p (position t (F.u z t).1 (F.u z t).2))

structure SectionLift (F : Flow p (2*π)) (A B τ s : ℝ) (Z : ℝ → Plane) where
  e : OpenPartialHomeomorph Plane Plane
  E : Plane → Plane
  sm : SmallError 2 |τ| 1 5 E
  rep : F.Represents e A B s 1 5 (twistStep τ s E)
  meets : MeetsGraphs 1 5 (twistStep τ s E)
  inverse : ∀ x : Plane, x.2 ∈ Icc 1 5 → AnalyticAt ℝ (e.symm : Plane → Plane) (s • polarPoint A B x)
  regular : ∀ x : Plane, x.2 ∈ Icc 1 5 → RegularLaunch F e (e.symm (s • polarPoint A B x))
  X : ℝ → ℝ
  I : ℝ → ℝ
  cx : Continuous X
  ci : Continuous I
  degree : ∀ t, X (t+2*π) = X t+2*π
  inside : ∀ t, I t ∈ Icc 1 5
  chart : ∀ t, Z t = e.symm (s • polarPoint A B (X t,I t))
  finite : ∀ r, GoodFrequency τ s r →
    CircleSolutionWith GraphBounds τ s r E

theorem MagneticTwist.lifted_sections (h : g.MagneticTwist A B τ)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega)
    (ht : τ ≠ 0) {S : Set ℝ} (hS : S ∈ 𝓝[≠] 0) :
    g.RotatingSectionsWith τ (fun s _ Z => s ∈ S ∧ Nonempty (SectionLift g A B τ s Z)) := by
  intro U hu
  obtain ⟨n,ε,he,solve⟩ := (correction_problem ht).step.graph_circle
  obtain ⟨e,E,src,h0,d,ae,inv,all⟩ := h.small_twist_smooth hh hp hA hB ha hb hd zero_lt_one 5
  have ab := axes_product hA hB ha hb hd
  have ce : Tendsto e (𝓝 (0:Plane)) (𝓝 0) := by
    simpa only [h0] using (e.continuousAt src).tendsto
  have dir := section_direction e h0 d hA hB
  have rt : Tendsto g.returnMap (𝓝 0) (𝓝 0) := by
    have fix : g.returnMap 0 = 0 := g.zero _ ⟨neg_le_self (by positivity),le_rfl⟩
    simpa only [fix] using (g.return_smooth hh hp 1).continuousAt.tendsto
  have extra : ∀ᶠ y in 𝓝 0, RegularLaunch g e y := by
      have rad : {z : Plane | 0 < 1+z.1} ∈ 𝓝 0 :=
        (isOpen_lt continuous_const (continuous_const.add continuous_fst)).mem_nhds (by simp)
      have pos : ∀ᶠ y in 𝓝 (0:Plane), 0 < weight p y :=
        ((weight_cont hh).continuousAt rad).eventually (lt_mem_nhds (by rw [weight_axis hp]; norm_num))
      filter_upwards [rt.eventually ae.eventually_analyticAt,ae.eventually_analyticAt,
        pos,g.weighted_det hh hp,g.solution.eventually_nhds] with y ar ay py det sol
      exact ⟨ar,ay,py,det.2,sol⟩
  have small := small_graphs hA hB ab e src h0 (inter_mem hu (inter_mem (ce inv) (inter_mem dir extra)))
  obtain ⟨s,⟨⟨⟨solver,graphs⟩,sm,rep,hit⟩,⟨r,hf⟩,hs,margin⟩,mem,bdE,_⟩ :=
    ((((solve.and small).and (all n ε he)).and ((good_frequency ht).and
      (eventually_mem_nhdsWithin.and (transform_margin τ)))).and
      ((eventually_mem_set.mpr hS).and (all 2 |τ| (abs_pos.mpr ht)))).exists
  obtain ⟨H,V,f,⟨⟨ch,sv⟩,_⟩,cv,per,pv,cf,pf,bd,fx,rot⟩ := (solver r hf _ sm).rotation hf hit
  obtain ⟨K,sub,hk,fr⟩ := graphs f cf pf bd
  have act (t : ℝ) : r+V t ∈ Icc 1 5 := fx t ▸ bd (H t)
  have tgt (t : ℝ) := (rep (H t,r+V t) (act t)).1
  let Z := fun t => e.symm (s • polarPoint A B (H t,r+V t))
  obtain ⟨_,pz,inj⟩ := polar_embedding hA hB ab hs cv per pv
    (fun t => lt_of_lt_of_le zero_lt_one (act t).1) tgt
  have whole (x : Plane) (hx : x.2 ∈ Icc 1 5) :
      AnalyticAt ℝ (e.symm : Plane → Plane) (s • polarPoint A B x) ∧
      RegularLaunch g e (e.symm (s • polarPoint A B x)) := by
    obtain ⟨L,ls,hl,fl⟩ := graphs (fun _ => x.2) continuous_const
      (fun _ => rfl) (fun _ => hx)
    have atL : e.symm (s • polarPoint A B x) ∈ frontier L := by
      rw [fl]
      exact ⟨x.1,rfl⟩
    have reg : AnalyticAt ℝ (e.symm : Plane → Plane) (e (e.symm (s • polarPoint A B x))) :=
      (ls (hl.compact.isClosed.frontier_subset atL)).2.1
    rw [e.right_inv (rep x hx).1] at reg
    exact ⟨reg,(ls (hl.compact.isClosed.frontier_subset atL)).2.2.2⟩
  have smooth : ContDiff ℝ 17 Z := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    have reg : ContDiffAt ℝ 17 e.symm (s • polarPoint A B (H t,r+V t)) :=
      (whole _ (act t)).1.contDiffAt
    have input : ContDiff ℝ 17 (fun x => (H x,r+V x)) :=
      ch.prodMk (contDiff_const.add sv)
    have pp : ContDiffAt ℝ 17 (polarPoint A B) (H t,r+V t) := polar_smooth A B (H t,r+V t) (zero_lt_one.trans_le (act t).1) 17
    have cp := pp.comp (f := fun x => (H x,r+V x)) t input.contDiffAt
    have cs := (contDiffAt_const (c := s) (x := t) (𝕜 := ℝ) (n := 17)).smul cp
    exact reg.comp t cs
  refine ⟨K,sub.trans inter_subset_left,hk,s,r,Z,hs,hf,margin r hf,smooth,pz,inj,?_,⟨mem,⟨⟨e,E s,bdE,rep,hit,fun x hx => (whole x hx).1,fun x hx => (whole x hx).2,H,fun t => r+V t,H.continuous,
      continuous_const.add cv,per,act,fun _ => rfl,fun u hu => solver u hu _ sm⟩⟩⟩,?_,?_⟩
  · refine ⟨H,H.continuous,per,?_⟩
    intro t
    have mem : Z t ∈ frontier K := by
      rw [fr]
      exact ⟨H t,by simp only [fx,Z]⟩
    exact (sub (hk.compact.isClosed.frontier_subset mem)).2.2.1 s (H t) (r+V t) hs
      (zero_lt_one.trans_le (act t).1) (e.right_inv (tgt t))
  · rw [fr]
    apply Set.Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      obtain ⟨t,rfl⟩ := H.surjective x
      exact ⟨t,by simp only [Z,fx]⟩
    · rintro _ ⟨t,rfl⟩
      exact ⟨H t,by simp only [Z,fx]⟩
  intro t
  obtain ⟨_,source,_,ret⟩ := rep (H t,r+V t) (act t)
  rw [rot t] at ret
  exact (e.left_inv source).symm.trans (congrArg e.symm ret)

theorem MagneticTwist.rotating_sections (h : g.MagneticTwist A B τ)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega)
    (ht : τ ≠ 0) : g.RotatingSections τ := by
  intro U hu
  obtain ⟨K,sub,hk,s,r,Z,hs,hf,m,c,per,inj,dir,_,fr,act⟩ :=
    h.lifted_sections hh hp hA hB ha hb hd ht (S := univ) univ_mem U hu
  exact ⟨K,sub,hk,s,r,Z,hs,hf,m,c,per,inj,dir,fr,act⟩

end PlasmaLean.Circular.Construction.Flow
