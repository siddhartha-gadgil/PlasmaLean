/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.SmoothEndpoint
public import PlasmaLean.Theory.Circular.TubeFlow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Smooth returns for a small phase-dependent drift -/

public section
namespace PlasmaLean.Circular
open Filter Set Metric Real
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem local_flow {T : ℝ} (ht : 0 < T) {F : ℝ → E → E}
    (sm : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 (Function.uncurry F) (t,0))
    (zero : ∀ t ∈ Icc 0 T, F t 0 = 0) :
    ∃ X : E → ℝ → E,
      (∀ᶠ y in 𝓝 (0:E), X y 0 = y ∧ ∀ t ∈ Icc 0 T,
        HasDerivAt (X y) (F t (X y t)) t ∧ ContinuousAt (Function.uncurry X) (y,t)) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ y in 𝓝 (0:E), ∀ t ∈ Icc 0 T, ‖X y t‖ < δ := by
  let f := Function.uncurry F
  have c : ContinuousOn (fderiv ℝ f) (Icc 0 T ×ˢ {(0:E)}) := by
    rintro ⟨t,x⟩ ⟨ht',hx⟩
    change x = 0 at hx
    subst x
    exact ((sm t ht').continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_singleton).exists_bound_of_continuousOn c
  let K : NNReal := ⟨|M|+1,by positivity⟩
  let U := {w | ContDiffAt ℝ 1 f w ∧ ‖fderiv ℝ f w‖ ≤ (K:ℝ)}
  have sub : Icc 0 T ×ˢ {(0:E)} ⊆ interior U := by
    rintro ⟨t,x⟩ ⟨ht',hx⟩
    change x = 0 at hx
    subst x
    have h : ‖fderiv ℝ f (t,0)‖ < K :=
      (hM (t,0) ⟨ht',rfl⟩).trans_lt (by change M < |M|+1; linarith [le_abs_self M])
    exact mem_interior_iff_mem_nhds.mpr (((sm t ht').eventually (by simp)).and
      (((sm t ht').continuousAt_fderiv one_ne_zero).norm.eventually (ge_mem_nhds h)))
  obtain ⟨u,v,_,hv,h1,h2,h3⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    isOpen_interior sub
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (h2 (mem_singleton _)))
  let S := Icc 0 T ×ˢ closedBall (0:E) r
  have reg : S ⊆ U := fun w hw => interior_subset (h3 ⟨h1 hw.1,hb hw.2⟩)
  let p := fun t => min T (max 0 t)
  have mem (t : ℝ) : p t ∈ Icc 0 T :=
    ⟨le_min ht.le (le_max_left _ _),min_le_left _ _⟩
  have cp : Continuous p := by unfold p; fun_prop
  let G := fun t => F (p t)
  have cg (x : E) (hx : x ∈ closedBall (0:E) r) : Continuous (fun t => G t x) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (reg (a := (p t,x)) ⟨mem t,hx⟩).1.continuousAt.comp
      (f := fun t => (p t,x)) (cp.continuousAt.prodMk_nhds continuousAt_const)
  have lg (t : ℝ) : LipschitzOnWith K (G t) (closedBall 0 r) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro x hx y hy
    have cv : Convex ℝ S := (convex_Icc _ _).prod (convex_closedBall _ _)
    have h := cv.norm_image_sub_le_of_norm_fderiv_le (f := f) (𝕜 := ℝ)
      (fun _ hw => (reg hw).1.differentiableAt one_ne_zero) (fun _ hw => (reg hw).2)
      (x := (p t,y)) (y := (p t,x)) ⟨mem t,hy⟩ ⟨mem t,hx⟩
    simpa only [G,f,Function.uncurry,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
      max_eq_right (norm_nonneg _)] using h
  obtain ⟨X,C,hX⟩ := TubeFlow.small_family (f := G) (T := T+1) (by positivity) hr
    (fun t _ => zero _ (mem t)) (fun x hx => (cg x hx).continuousOn) (fun t _ => lg t)
  have incl (t : ℝ) (h : t ∈ Icc 0 T) : t ∈ Ioo (-(T+1)) (T+1) :=
    ⟨by linarith [h.1],by linarith [h.2]⟩
  refine ⟨X,?_,?_⟩
  · filter_upwards [hX,ball_mem_nhds (0:E) zero_lt_one] with y hy hyb
    have by' := ball_subset_closedBall hyb
    refine ⟨hy.1,?_⟩
    intro t ht'
    have dx := (hy.2 t (Ioo_subset_Icc_self (incl t ht'))).2.2.1
    refine ⟨by simpa [G,p,max_eq_right ht'.1,min_eq_right ht'.2] using dx,?_⟩
    rw [Metric.continuousAt_iff']
    intro ε he
    have ts : Tendsto Prod.snd (𝓝 (y,t)) (𝓝 t) := continuousAt_snd
    have tn : Tendsto Prod.fst (𝓝 (y,t)) (𝓝 y) := continuousAt_fst
    have close : ∀ᶠ z : E × ℝ in 𝓝 (y,t), (C:ℝ)*‖z.1-y‖ < ε/2 :=
      ((tendsto_const_nhds.mul (tn.sub_const y).norm)).eventually
        (gt_mem_nhds (by simpa using half_pos he))
    filter_upwards [close,ts.eventually (isOpen_Ioo.mem_nhds (incl t ht')),
      ts.eventually (dx.continuousAt (ball_mem_nhds _ (half_pos he))),
      tn.eventually (mem_of_superset (isOpen_ball.mem_nhds hyb) ball_subset_closedBall)] with z hz bt near bz
    refine (dist_triangle _ (X y z.2) _).trans_lt ?_
    have b := ((hy.2 z.2 (Ioo_subset_Icc_self bt)).2.2.2).norm_sub_le bz by'
    rw [dist_eq_norm]
    exact (add_lt_add (b.trans_lt hz) (show dist (X y z.2) (X y t) < ε/2 from near)).trans_eq
      (add_halves ε)
  intro δ hd
  have b : ∀ᶠ y : E in 𝓝 0, (C:ℝ)*‖y‖ < δ :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by simpa using hd))
  filter_upwards [hX,b] with y hy by' t ht'
  exact (hy.2 t (Ioo_subset_Icc_self (incl t ht'))).1.trans_lt by'

private theorem positive_endpoint {T : ℝ} (ht : 0 < T) {F : ℝ → E → E} {X : E → ℝ → E}
    (sm : ∀ t ∈ Icc 0 T, ∀ n : ℕ, ContDiffAt ℝ n (Function.uncurry F) (t,0))
    (sol : ∀ᶠ y in 𝓝 (0:E), X y 0 = y ∧ ∀ t ∈ Icc 0 T,
        HasDerivAt (X y) (F t (X y t)) t ∧ ContinuousAt (Function.uncurry X) (y,t))
    (small : ∀ δ : ℝ, 0 < δ → ∀ᶠ y in 𝓝 (0:E), ∀ t ∈ Icc 0 T, ‖X y t‖ < δ)
    (n : ℕ) : ContDiffAt ℝ n (fun y => X y T) 0 := by
  let q := fun t : ℝ => T*t^2
  let G := fun t z => (T*(2*t)) • F (q t) z
  let Y := fun y t => X y (q t)
  have mem (t : ℝ) (h : t ∈ Icc (-1) 1) : q t ∈ Icc 0 T := by
    refine ⟨by unfold q; positivity,mul_le_of_le_one_right ht.le ?_⟩
    nlinarith [h.1,h.2]
  have eq : (fun y => X y T) = fun y => Y y 1 := by simp [Y,q]
  rw [eq]
  apply FlowVariation.smooth_endpoint n (T := 1) (F := G) zero_le_one
  · intro t h m
    have c : ContDiffAt ℝ m (fun w : ℝ × E => (q w.1,w.2)) (t,0) := by unfold q; fun_prop
    have b : ContDiffAt ℝ m (fun w : ℝ × E => T*(2*w.1)) (t,0) := by fun_prop
    exact b.smul ((sm _ (mem t h) m).comp (g := Function.uncurry F) (f := fun w : ℝ × E => (q w.1,w.2)) (t,0) c)
  · filter_upwards [sol] with y hy
    refine ⟨by simp [Y,q,hy.1],?_⟩
    intro t h
    have d : HasDerivAt q (T*(2*t)) t := by
      simpa [q] using (hasDerivAt_pow 2 t).const_mul T
    exact (hy.2 _ (mem t h)).1.scomp t d
  intro δ hd
  filter_upwards [small δ hd] with y hy t h
  exact hy _ (mem t h)

/-- The phase interval is one-sided. A quadratic time change gives a two-sided
variational equation without assuming smoothness at negative phases. -/
theorem drift_flow {a : ℝ} {H : ℝ × ℝ × ℝ × E → E}
    (sm : ∀ u ∈ Icc 0 (2*π), ∀ n : ℕ, ContDiffAt ℝ n H (u,0,a,0)) :
    ∃ f : (ℝ × ℝ × E) → ℝ → E,
      ContDiffAt ℝ 2 (fun p => f p (2*π)) (0,a,0) ∧
      (∀ᶠ p in 𝓝 ((0:ℝ),a,(0:E)), f p 0=p.2.2 ∧ ∀ u∈Icc 0 (2*π),
        HasDerivAt (f p) (p.1 • H (u,p.1,p.2.1,f p u)) u) ∧
      (∀ U∈𝓝 (0:E), ∀ᶠ p in 𝓝 ((0:ℝ),a,(0:E)), ∀ u∈Icc 0 (2*π), f p u∈U) ∧
      (∀ᶠ p in 𝓝 ((0:ℝ),a,(0:E)), ∀ u∈Icc 0 (2*π), ContinuousAt (Function.uncurry f) (p,u)) := by
  let P := (ℝ × ℝ) × E
  let F : ℝ → P → P := fun t y => (0,y.1.1 • H (t,y.1.1,a+y.1.2,y.2))
  have cf (t : ℝ) (ht : t ∈ Icc 0 (2*π)) (n : ℕ) :
      ContDiffAt ℝ n (Function.uncurry F) (t,0) := by
    let h := fun w : ℝ × ((ℝ × ℝ) × E) => (w.1,w.2.1.1,a+w.2.1.2,w.2.2)
    have c : ContDiffAt ℝ n h (t,0) := by unfold h; fun_prop
    have ch : ContDiffAt ℝ n H (h (t,0)) := by simpa [h] using sm _ ht n
    have b : ContDiffAt ℝ n (fun w : ℝ × ((ℝ × ℝ) × E) => w.2.1.1) (t,0) := by fun_prop
    exact contDiffAt_const.prodMk (b.smul (ch.comp (t,0) c))
  obtain ⟨X,sol,small⟩ := local_flow (F := F) two_pi_pos (fun t ht => cf t ht 1)
    (fun t _ => by simp [F,Prod.mk_zero_zero])
  let L := fun p : ℝ × ℝ × E => ((p.1,p.2.1-a),p.2.2)
  have cl : ContDiff ℝ 2 L := by unfold L; fun_prop
  have l0 : L (0,a,0) = 0 := by simp [L,Prod.mk_zero_zero]
  have tl : Tendsto L (𝓝 (0,a,0)) (𝓝 0) := l0 ▸ cl.continuous.tendsto _
  let f := fun p t => (X (L p) t).2
  refine ⟨f,?_,?_,?_,?_⟩
  · have c : ContDiffAt ℝ 2 (fun y => X y (2*π)) (L (0,a,0)) := by
      rw [l0]
      simpa using positive_endpoint two_pi_pos cf sol small 2
    exact (c.comp (0,a,0) cl.contDiffAt).snd
  · filter_upwards [tl.eventually sol] with p hp
    refine ⟨by simp [f,hp.1,L],?_⟩
    intro u hu
    have dp (t : ℝ) (ht : t ∈ Icc 0 (2*π)) :
        HasDerivAt (fun z => (X (L p) z).1) 0 t :=
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) E).hasFDerivAt.comp_hasDerivAt t (hp.2 t ht).1
    have eq : (X (L p) u).1 = (X (L p) 0).1 := by
      apply (convex_Icc (0:ℝ) (2*π)).is_const_of_fderivWithin_eq_zero
        (𝕜 := ℝ) (f := fun z => (X (L p) z).1) _ _ hu (left_mem_Icc.mpr two_pi_pos.le)
      · exact fun t ht => (dp t ht).differentiableAt.differentiableWithinAt
      intro t ht
      rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc two_pi_pos _ ht)
        (dp t ht).differentiableAt,(dp t ht).hasFDerivAt.fderiv]
      ext <;> simp
    rw [hp.1] at eq
    have d := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) E).hasFDerivAt.comp_hasDerivAt u (hp.2 u hu).1
    change HasDerivAt (f p) ((X (L p) u).1.1 • H (u,(X (L p) u).1.1,a+(X (L p) u).1.2,f p u)) u at d
    rw [eq] at d
    simpa only [L,add_sub_cancel] using d
  · intro U hU
    obtain ⟨δ,hd,sub⟩ := Metric.mem_nhds_iff.mp hU
    filter_upwards [tl.eventually (small δ hd)] with p hp t ht
    apply sub
    rw [Metric.mem_ball,dist_zero_right]
    exact (norm_snd_le _).trans_lt (hp t ht)
  filter_upwards [tl.eventually sol] with p hp t ht
  have c : ContinuousAt (fun w : (ℝ × ℝ × E) × ℝ => (L w.1,w.2)) (p,t) :=
    (cl.continuous.continuousAt.comp continuousAt_fst).prodMk_nhds continuousAt_snd
  exact ((hp.2 t ht).2.comp (f := fun w : (ℝ × ℝ × E) × ℝ => (L w.1,w.2)) c).snd

end PlasmaLean.Circular
