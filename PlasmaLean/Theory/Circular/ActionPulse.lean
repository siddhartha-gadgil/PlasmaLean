/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.PeakFamily
public import PlasmaLean.Theory.Circular.StepVariation
public import PlasmaLean.Theory.Circular.ActionIteration

/-! # A uniform inverse-square return horizon for a family of action peaks -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular
open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a m : ℝ} {J : ℝ × E → ℝ} {F : ℝ × ℝ × E → E} {c : ℝ → E}

/-- Local hypotheses on the return. The first-order displacement
annihilates the differential of the action. -/
structure TangentReturn (J : ℝ × E → ℝ) (a : ℝ) (F : ℝ × ℝ × E → E) : Prop where
  smooth : ContDiffAt ℝ 2 F (0,a,0)
  base : ∀ᶠ x in 𝓝 (a,(0:E)), F (0,x) = x.2
  tangent : ∀ᶠ x in 𝓝 (a,(0:E)),
    fderiv ℝ (fun y => J (x.1,y)) x.2 (fderiv ℝ F (0,x) (1,0)) = 0

variable [FiniteDimensional ℝ E]

private theorem short_steps (h : TangentReturn J a F) :
    ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ᶠ p in 𝓝 ((0:ℝ),a), ∀ x : E, ‖x‖ ≤ R →
      ‖F (p.1,p.2,x)-x‖ < R/2 := by
  have u : ∀ᶠ x in 𝓝 (0:E), F (0,a,x) = x ∧ ContDiffAt ℝ 2 F (0,a,x) := by
    have t : Tendsto (fun x : E => (a,x)) (𝓝 0) (𝓝 (a,0)) :=
      continuousAt_const.prodMk_nhds continuousAt_id
    exact (t.eventually h.base).and ((tendsto_const_nhds.prodMk_nhds t).eventually
      (h.smooth.eventually (by norm_num)))
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp u
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hr).filter_mono
    nhdsWithin_le_nhds] with R hR hlt
  have pos : 0 < R := hR
  let G := fun p : (ℝ × ℝ) × E => F (p.1.1,p.1.2,p.2)-p.2
  have inc : {((0:ℝ),a)} ×ˢ closedBall (0:E) R ⊆ interior {p | ‖G p‖ < R/2} := by
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    change p = (0,a) at hp
    subst p
    obtain ⟨eq,cf⟩ := sub (closedBall_subset_closedBall hlt.le hx)
    have cg : ContinuousAt G ((0,a),x) :=
      (cf.continuousAt.comp (f := fun p : (ℝ × ℝ) × E => (p.1.1,p.1.2,p.2))
        (by fun_prop)).sub continuousAt_snd
    exact mem_interior_iff_mem_nhds.mpr (cg.norm.eventually
      (gt_mem_nhds (by simpa [G,eq] using half_pos pos)))
  obtain ⟨U,V,ho,_,hU,hV,sub'⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) isOpen_interior inc
  filter_upwards [ho.mem_nhds (hU (mem_singleton _))] with p hp x hx
  have hxx : x ∈ closedBall (0:E) R := by simpa using hx
  have z : (p,x) ∈ {p | ‖G p‖ < R/2} := interior_subset (sub' ⟨hp,hV hxx⟩)
  exact z

/-- A single product neighbourhood of drift, energy and launch works
for all the returns in the budget. -/
def ReturnHorizon (F : ℝ × ℝ × E → E) (a : ℝ) : Prop :=
  ∀ U ∈ 𝓝 (a,(0:E)), ∃ T : ℝ, 0 < T ∧
    ∀ᶠ p in 𝓝 ((0:ℝ),a,(0:E)), ∀ n : ℕ, (n:ℝ)*p.1^2 ≤ T →
      (p.2.1,(fun x => F (p.1,p.2.1,x))^[n] p.2.2) ∈ U

theorem PeakFamily.horizon (peak : PeakFamily J a c m) (cj : ContDiffAt ℝ 2 J (a,0))
    (h : TangentReturn J a F) : ReturnHorizon F a := by
  intro U hu
  obtain ⟨C,hC,change⟩ := action_variation cj h.smooth h.base h.tangent
  let o : ℝ × ℝ × E := (0,a,0)
  have snd : Tendsto Prod.snd (𝓝 o) (𝓝 (a,(0:E))) := continuousAt_snd
  obtain ⟨r,hr,good⟩ := Metric.mem_nhds_iff.mp
    (change.and (snd.eventually (peak.barrier.and (eventually_mem_set.mpr hu))))
  obtain ⟨R,step,rpos,small⟩ := ((short_steps h).and
    ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and ((eventually_lt_nhds (half_pos hr)).filter_mono
      nhdsWithin_le_nhds))).exists
  have rp : 0 < R := rpos
  have mp := peak.positive
  have cp : Tendsto (fun p : ℝ × ℝ × E => c p.2.1) (𝓝 o) (𝓝 0) := by
    rw [← peak.center]
    exact (peak.regular 0).continuousAt.tendsto.comp (continuous_fst.tendsto _ |>.comp snd)
  have init : ∀ᶠ p in 𝓝 o, J (p.2.1,c p.2.1)-J p.2 < m*R^2/16 := by
    have lim := cj.continuousAt.tendsto.comp (((continuous_fst.tendsto _).comp snd).prodMk_nhds cp)
    exact (lim.sub (cj.continuousAt.tendsto.comp snd)).eventually
      (gt_mem_nhds (by rw [sub_self]; positivity))
  have pp : Tendsto (fun p : ℝ × ℝ × E => (p.1,p.2.1)) (𝓝 o) (𝓝 (0,a)) :=
    continuousAt_fst.prodMk_nhds (continuousAt_fst.comp continuousAt_snd)
  refine ⟨m*R^2/16/C,by positivity,?_⟩
  filter_upwards [init,
    snd.eventually ((continuous_snd.tendsto _).eventually (ball_mem_nhds _ (by positivity : 0 < R/4))),
    pp.eventually step,ball_mem_nhds o hr,
    cp.eventually (ball_mem_nhds _ (by positivity : 0 < R/4))] with p loss pz near distp pc' n budget
  have center : ‖c p.2.1‖ < R/4 := by simpa using pc'
  have start : ‖p.2.2-c p.2.1‖ < R/2 := by
    have d : ‖p.2.2‖ < R/4 := by simpa using pz
    exact (norm_sub_le ..).trans_lt (by linarith)
  have mem (x : E) (hx : ‖x-c p.2.1‖ < R) : (p.1,p.2.1,x) ∈ ball o r := by
    simp only [o,mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right] at distp ⊢
    exact ⟨distp.1,distp.2.1,(norm_le_norm_sub_add x (c p.2.1)).trans_lt (by linarith)⟩
  let P := fun x => F (p.1,p.2.1,x)
  have hc (x : E) (hx : ‖x-c p.2.1‖ < R/2) :
      ‖P x-c p.2.1‖ < R ∧ J (p.2.1,x)-J (p.2.1,P x) ≤ C*p.1^2 := by
    have b := near x ((norm_le_norm_sub_add x (c p.2.1)).trans (by linarith))
    have q : |J (p.2.1,P x)-J (p.2.1,x)| ≤ C*p.1^2 := (good (mem x (by linarith))).1
    exact ⟨(norm_sub_le_norm_sub_add_norm_sub (P x) x _).trans_lt (by
      change ‖P x-x‖ < R/2 at b
      linarith),by linarith [(abs_le.mp q).1]⟩
  have lim : (n:ℝ)*(C*p.1^2) ≤ m*R^2/16 := by
    linarith [(le_div_iff₀ hC).mp budget]
  have v := iterate_peak (J := fun x => J (p.2.1,x)) mp rp (by positivity : 0 ≤ C*p.1^2)
    (fun x hx => (good (mem x hx)).2.1) hc start loss.le lim
  exact (good (mem (P^[n] p.2.2) (v.1.trans (half_lt_self rp)))).2.2

end PlasmaLean.Circular
