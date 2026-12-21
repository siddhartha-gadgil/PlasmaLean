/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularFlow
public import PlasmaLean.Theory.Circular.Isolated

/-! # Isolation of the circular magnetic axis at each fixed return count

The launch neighbourhood may depend on the chosen count. The result
does not exclude periodic lines with periods growing without bound.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction
open PolynomialField Real Set Harmonic Axis Filter Topology Metric

variable {p : Poly} {T : ℝ}

private theorem forward_tube {r : ℝ} {K : NNReal}
    (u du : ℝ → Plane) (hinit : ‖u 0‖ < r) (hsz : ‖u 0‖ * exp (K*T) < r)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt u (du t) t)
    (hl : ∀ t ∈ Icc 0 T, u t ∈ closedBall (0:Plane) r → ‖du t‖ ≤ K * ‖u t‖) :
    ∀ t ∈ Icc 0 T, u t ∈ closedBall (0:Plane) r := by
  have hc : ContinuousOn (fun t => ‖u t‖) (Icc 0 T) :=
    fun t ht => (hd t ht).continuousAt.norm.continuousWithinAt
  intro t ht
  rw [mem_closedBall, dist_zero_right]
  by_contra! hout
  let hits := Icc 0 T ∩ (fun t => ‖u t‖) ⁻¹' ({r} : Set ℝ)
  have compact : IsCompact hits := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have reach (s : ℝ) (hs : s ∈ Icc 0 T) (hh : r ≤ ‖u s‖) :
      ∃ w ∈ hits, w ≤ s := by
    obtain ⟨w,hw,he⟩ := intermediate_value_Icc hs.1
      (hc.mono (Icc_subset_Icc_right hs.2)) (show r ∈ Icc ‖u 0‖ ‖u s‖ from ⟨hinit.le,hh⟩)
    exact ⟨w, ⟨⟨hw.1,hw.2.trans hs.2⟩,he⟩, hw.2⟩
  obtain ⟨w,hw,_⟩ := reach t ht hout.le
  obtain ⟨a,ha,hmin⟩ := compact.exists_isMinOn ⟨w,hw⟩ (continuousOn_id (s := hits))
  have hhit : ‖u a‖ = r := ha.2
  have loc : Icc 0 a ⊆ Icc 0 T := Icc_subset_Icc_right ha.1.2
  have inside (s : ℝ) (hs : s ∈ Icc 0 a) : u s ∈ closedBall (0:Plane) r := by
    rw [mem_closedBall, dist_zero_right]
    by_contra! h
    obtain ⟨b,hb,hbs⟩ := reach s (loc hs) h.le
    have hab : a ≤ b := hmin hb
    have he : s = a := hs.2.antisymm (hab.trans hbs)
    exact (lt_irrefl r) (by simpa only [he,hhit] using h)
  have hbound := TubeFlow.pair_bound (u := u) (v := fun _ => (0:Plane))
    (du := du) (dv := fun _ => 0) (K := K)
    ha.1.1 (fun t ht => hd t (loc ht)) (fun t _ => hasDerivAt_const t _) (by
      intro t ht
      simpa using hl t (loc ht) (inside t ht))
  rw [sub_zero,sub_zero,hhit] at hbound
  exact hsz.not_ge (hbound.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha.1.2 K.coe_nonneg)) (norm_nonneg _)))

/-- Small launches stay uniformly close to the axis in both time directions. -/
theorem Flow.small (flow : Flow p T) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ z in 𝓝 (0:Plane), ∀ t ∈ Icc (-T) T, ‖flow.u z t‖ < δ := by
  obtain ⟨r,K,hr,hreg⟩ := velocity_tube hh hp T
  let d := min r (δ/2)
  have h : 0 < d := lt_min hr (half_pos hδ)
  have hsmall : ∀ᶠ z in 𝓝 (0:Plane), ‖z‖ * exp (K*T) < d :=
    (continuousAt_id.norm.mul continuousAt_const).eventually (gt_mem_nhds (by simpa using h))
  filter_upwards [flow.solution,hsmall,ball_mem_nhds (0:Plane) h] with z hz hsz hball
  let u := flow.u z
  let du := fun t => speed p t (u t)
  have h0 : u 0 = z := hz.1
  have hi : ‖u 0‖ < d := by simpa [h0] using hball
  rw [← h0] at hsz
  have hd (t : ℝ) (ht : t ∈ Icc (-T) T) : HasDerivAt u (du t) t := (hz.2 t ht).1
  have hl (t : ℝ) (ht : t ∈ Icc (-T) T) (hm : u t ∈ closedBall (0:Plane) d) :
      ‖du t‖ ≤ K * ‖u t‖ := by
    have b := (hreg t ht).1.norm_sub_le
      (closedBall_subset_closedBall (min_le_left r (δ/2)) hm) (mem_closedBall_self hr.le)
    change ‖du t - speed p t 0‖ ≤ _ at b
    rw [show speed p t 0 = 0 from velocity_zero hp t,sub_zero,sub_zero] at b
    exact b
  intro t ht
  suffices u t ∈ closedBall (0:Plane) d by
    rw [mem_closedBall,dist_zero_right] at this
    exact this.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))
  rcases le_total 0 t with ht0|ht0
  · have sub : Icc 0 T ⊆ Icc (-T) T := Icc_subset_Icc_left (by linarith [ht.2])
    exact forward_tube (K := K) u du hi hsz (fun s hs => hd s (sub hs))
      (fun s hs => hl s (sub hs)) t ⟨ht0,ht.2⟩
  · have sub (s : ℝ) (hs : s ∈ Icc 0 T) : -s ∈ Icc (-T) T := by
      constructor <;> linarith [hs.1,hs.2]
    have a := forward_tube (K := K) (T := T) (fun s => u (-s)) (fun s => -du (-s))
      (by simpa using hi) (by simpa using hsz)
      (fun s hs => by simpa [Function.comp_def] using
        (hd (-s) (sub s hs)).scomp s (hasDerivAt_id' s).neg)
      (fun s hs hm => by simpa using hl (-s) (sub s hs) hm)
      (-t) ⟨by linarith,by linarith [ht.1]⟩
    simpa using a

/-- The forward endpoint map is Lipschitz on a small launch neighbourhood. -/
theorem Flow.endpoint_lipschitz (flow : Flow p T)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (hT : 0 ≤ T) :
    ∃ L : NNReal, ∀ᶠ z in 𝓝 ((0,0) : Plane × Plane),
      ‖flow.u z.1 T - flow.u z.2 T‖ ≤ L * ‖z.1 - z.2‖ := by
  obtain ⟨r,K,hr,hreg⟩ := velocity_tube hh hp T
  have hsub : Icc 0 T ⊆ Icc (-T) T := Icc_subset_Icc_left (by linarith)
  have hmem : ∀ᶠ z in 𝓝 (0:Plane), ∀ t ∈ Icc 0 T, flow.u z t ∈ closedBall (0:Plane) r := by
    filter_upwards [flow.small hh hp r hr] with z hz t ht
    simpa only [mem_closedBall,dist_zero_right] using (hz t (hsub ht)).le
  refine ⟨⟨exp (K*T), (exp_pos _).le⟩,?_⟩
  have good := flow.solution.and hmem
  have hf : Tendsto (@Prod.fst Plane Plane) (𝓝 (0,0)) (𝓝 0) := continuousAt_fst
  have hs : Tendsto (@Prod.snd Plane Plane) (𝓝 (0,0)) (𝓝 0) := continuousAt_snd
  filter_upwards [hf.eventually good,hs.eventually good] with z hx hy
  have b := TubeFlow.pair_bound (K := K) (u := flow.u z.1) (v := flow.u z.2)
    (du := fun t => speed p t (flow.u z.1 t)) (dv := fun t => speed p t (flow.u z.2 t))
    hT (fun t ht => (hx.1.2 t (hsub ht)).1) (fun t ht => (hy.1.2 t (hsub ht)).1)
    (fun t ht => (hreg t (hsub ht)).1.norm_sub_le (hx.2 t ht) (hy.2 t ht))
  rw [hx.1.1, hy.1.1, mul_comm] at b
  exact b

/-- The actual nonlinear return of any constructed flow has an isolated
fixed point at zero for each prescribed nonzero number of turns. -/
theorem Flow.isolated {m : ℕ} (flow : Flow p (m*(2*π)))
    (hh : IsHarmonic p) (hp : Seed.Fits p) (hm : m ≠ 0) :
    ∀ᶠ z in 𝓝 (0:Plane), flow.u z (m*(2*π)) = z → z = 0 := by
  have ht : (m:ℝ)*(2*π) ∈ Icc (-(m*(2*π))) (m*(2*π)) :=
    ⟨neg_le_self (by positivity),le_rfl⟩
  obtain ⟨L,hL⟩ := flow.endpoint_lipschitz hh hp (by positivity)
  apply isolated_fixed (f := fun z => flow.u z (m*(2*π)))
    (D := fun z => displacement z.1 z.2 (m*(2*π))) (K := L)
    hL (flow.zero _ ht) (fun z => flow.launch z.1 z.2 _ ht)
  rintro ⟨x,y⟩ hx
  have h := Linear.aperiodic (x := x) (y := y) hm (congrArg Prod.fst hx) (congrArg Prod.snd hx)
  exact Prod.ext h.1 h.2

/-- Existence and isolation for every fixed return count. -/
theorem isolated_flow {m : ℕ} (hh : IsHarmonic p) (hp : Seed.Fits p) (hm : m ≠ 0) :
    ∃ flow : Flow p (m*(2*π)), ∀ᶠ z in 𝓝 (0:Plane),
      flow.u z (m*(2*π)) = z → z = 0 := by
  obtain ⟨flow⟩ := flow_exists hh hp (T := m*(2*π)) (by positivity)
  exact ⟨flow,flow.isolated hh hp hm⟩

end PlasmaLean.Circular.Construction
