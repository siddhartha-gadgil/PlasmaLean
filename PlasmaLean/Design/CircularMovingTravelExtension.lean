/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTravelJet

/-! # Gluing analytic extensions of the travel chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PlasmaLean.Circular.Construction.Flow.Cauchy

namespace Travel
open scoped NNReal ENNReal

structure Patch (h : Input → ℝ) (x : Input) (r : ℝ) (F : Fn) : Prop where
  hol : ∀ z ∈ ball (emb x) r, DifferentiableAt ℂ F z
  eq : ∀ y, emb y ∈ ball (emb x) r → F (emb y) = (h y : ℂ)

theorem emb_dist (x y : Input) : dist (emb x) (emb y) = dist x y := by
  simp [emb,dist_eq_norm,← Complex.ofReal_sub,embedPoint,Prod.norm_def]

theorem emb_sub (x y : Input) : emb (x-y) = emb x - emb y := by
  ext <;> simp [emb,embedPoint]

theorem local_analytic_patch {h : Input → ℝ} {x : Input} (ha : AnalyticAt ℝ h x) :
    ∃ r : ℝ, 0 < r ∧ ∃ F, Patch h x r F ∧ AnalyticAt ℂ F (emb x) := by
  obtain ⟨p,R,hp⟩ := ha
  obtain ⟨r,hr,lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have pr := ENNReal.coe_pos.mp hr
  obtain ⟨C,_,bound⟩ := p.norm_mul_pow_le_of_lt_radius (lt.trans_le hp.r_le)
  let q : FormalMultilinearSeries ℂ Point ℂ := fun n => liftJet (p n)
  have rad : ((r/3 : ℝ≥0) : ℝ≥0∞) ≤ q.radius := by
    apply q.le_radius_of_bound C
    intro n
    calc
      _ ≤ (3^n * ‖p n‖) * ((r/3 : ℝ≥0) : ℝ)^n :=
        mul_le_mul_of_nonneg_right (liftJet_norm (p n)) (by positivity)
      _ = ‖p n‖ * (r:ℝ)^n := by
        push_cast
        rw [div_pow]
        field_simp
      _ ≤ C := bound n
  have zero : HasFPowerSeriesOnBall q.sum q 0 ((r/3 : ℝ≥0) : ℝ≥0∞) := by
    refine ⟨rad, by positivity, fun {y} hy => ?_⟩
    rw [zero_add]
    exact q.hasSum (eball_subset_eball rad hy)
  have trans := zero.comp_sub (emb x)
  rw [zero_add] at trans
  refine ⟨((r/3 : ℝ≥0) : ℝ), by positivity, fun z => q.sum (z-emb x),⟨?_,?_⟩,trans.analyticAt⟩
  · intro z hz
    exact (trans.analyticAt_of_mem (by rw [eball_coe]; exact hz)).differentiableAt
  · intro y hy
    have mem : y-x ∈ eball 0 R := by
      apply eball_subset_eball lt.le
      rw [eball_coe,mem_ball,dist_zero_right,← dist_eq_norm]
      rw [mem_ball,emb_dist] at hy
      exact hy.trans_le (by push_cast; linarith [r.coe_nonneg])
    have sum := Complex.ofRealCLM.hasSum (hp.hasSum mem)
    rw [add_sub_cancel] at sum
    rw [← emb_sub]
    simpa only [FormalMultilinearSeries.sum,q,liftJet_diag,Complex.ofRealCLM_apply] using sum.tsum_eq

theorem ball_unique {x y : Input} {r s : ℝ} {f g : Fn}
    (hf : ∀ z ∈ ball (emb x) r, DifferentiableAt ℂ f z)
    (hg : ∀ z ∈ ball (emb y) s, DifferentiableAt ℂ g z)
    (eq : ∀ a : Input, emb a ∈ ball (emb x) r →
      emb a ∈ ball (emb y) s → f (emb a) = g (emb a))
    {z : Point} (hx : z ∈ ball (emb x) r) (hy : z ∈ ball (emb y) s) :
    f z = g z := by
  let a := emb (z.1.re,z.2.1.re,z.2.2.re)
  let b := emb (z.1.im,z.2.1.im,z.2.2.im)
  let L := fun t : ℂ => a + t • b
  have dl : Differentiable ℂ L := by unfold L; fun_prop
  have endpt : L Complex.I = z := by
    ext <;> simp [L,a,b,emb,embedPoint,mul_comm Complex.I,Complex.re_add_im]
  have real (t : ℝ) : L t = emb (z.1.re+t*z.1.im,z.2.1.re+t*z.2.1.im,z.2.2.re+t*z.2.2.im) := by
    simp [L,a,b,emb,embedPoint]
  let U := L ⁻¹' (ball (emb x) r ∩ ball (emb y) s)
  have op : IsOpen U := (isOpen_ball.inter isOpen_ball).preimage dl.continuous
  have cv : Convex ℝ U := by
    intro p hp q hq c d hc hd cd
    have e : L (c • p + d • q) = c • L p + d • L q := by
      unfold L
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,cd,one_smul,add_smul,
        smul_assoc,smul_assoc]
    exact show L _ ∈ _ from e.symm ▸
      ((convex_ball (emb x) r).inter (convex_ball (emb y) s)) hp hq hc hd cd
  have center (u : ℂ) (v : ℝ) : dist (u.re:ℂ) v ≤ dist u v := by
    simpa [dist_eq_norm,← Complex.ofReal_sub] using Complex.abs_re_le_norm (u-(v:ℂ))
  have start (c : Input) : dist (L 0) (emb c) ≤ dist z (emb c) := by
    simp only [L,zero_smul,add_zero,Prod.dist_eq]
    simp only [a,emb,embedPoint]
    exact max_le_max (center _ _) (max_le_max (center _ _) (center _ _))
  have mem : (0:ℂ) ∈ U := ⟨(start x).trans_lt hx,(start y).trans_lt hy⟩
  have fin : Complex.I ∈ U := by simpa [U,endpt] using And.intro hx hy
  have df : DifferentiableOn ℂ (f ∘ L) U :=
    fun w hw => ((hf _ hw.1).comp w (dl w)).differentiableWithinAt
  have dg : DifferentiableOn ℂ (g ∘ L) U :=
    fun w hw => ((hg _ hw.2).comp w (dl w)).differentiableWithinAt
  have lim : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  have agree : ∀ᶠ t : ℝ in 𝓝[≠] 0, f (L t) = g (L t) := by
    filter_upwards [lim (mem_nhdsWithin_of_mem_nhds (op.mem_nhds mem))] with t ht
    change L t ∈ ball (emb x) r ∩ ball (emb y) s at ht
    rw [real] at ht ⊢
    exact eq _ ht.1 ht.2
  have res := (df.analyticOnNhd op).eqOn_of_preconnected_of_frequently_eq (dg.analyticOnNhd op)
    cv.isPreconnected mem (lim.frequently agree.frequently) fin
  simpa [endpt] using res


def Continues (h : Input → ℝ) (z : Point) (c : ℂ) :=
  ∃ x r F, Patch h x r F ∧ z ∈ ball (emb x) r ∧ F z = c

def extend (h : Input → ℝ) (z : Point) : ℂ := by
  classical
  exact if a : ∃ c, Continues h z c then a.choose else (h (z.1.re,z.2.1.re,z.2.2.re) : ℂ)

theorem Patch.agree {h : Input → ℝ} {x : Input} {r : ℝ} {F : Fn} (p : Patch h x r F) :
    EqOn (extend h) F (ball (emb x) r) := by
  intro z hz
  have a : ∃ c, Continues h z c := ⟨F z,x,r,F,p,hz,rfl⟩
  rw [extend,dite_eq_left a]
  obtain ⟨y,s,G,q,m,e⟩ := a.choose_spec
  exact e.symm.trans (ball_unique q.hol p.hol (fun b u v => (q.eq b u).trans (p.eq b v).symm) m hz)

theorem extend_spec {h : Input → ℝ} {x : Input} (a : AnalyticAt ℝ h x) :
    AnalyticAt ℂ (extend h) (emb x) ∧ extend h (emb x) = (h x : ℂ) := by
  obtain ⟨r,pr,F,p,hol⟩ := local_analytic_patch a
  have e : F =ᶠ[𝓝 (emb x)] extend h :=
    Filter.Eventually.mono (ball_mem_nhds _ pr) fun _ hw => (p.agree hw).symm
  exact ⟨hol.congr e,e.self_of_nhds.symm.trans (p.eq _ (mem_ball_self pr))⟩

def vector (h : Input → Space) (z : Point) : Vector3 :=
  fun i => extend (fun q => h q i) z

theorem vector_spec {h : Input → Space} {x : Input} (a : AnalyticAt ℝ h x) :
    AnalyticAt ℂ (vector h) (emb x) ∧ vector h (emb x) = liftVector (h x) := by
  have s (i : Fin 3) := extend_spec (((EuclideanSpace.proj i).analyticAt _).comp a)
  exact ⟨AnalyticAt.pi fun i => (s i).1,funext fun i => (s i).2⟩

theorem vector_real (h : Input → Space) (x : Input) : vector h (emb x) = liftVector (h x) := by
  funext i
  let f := fun q => h q i
  change extend f (emb x) = (f x : ℂ)
  by_cases a : ∃ c, Continues f (emb x) c
  · obtain ⟨y,r,F,p,m,_⟩ := a.choose_spec
    exact (p.agree m).trans (p.eq _ m)
  rw [extend,dite_eq_right a]
  rfl

end Travel
end Persist
end PlasmaLean.Circular.Construction.Flow
