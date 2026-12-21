/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBirthConstruction

/-! # Local control about a specified mirror birth -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Kinetic.GCLittlejohn Kinetic.VacuumLittlejohnLocal Contract Fields
open scoped RealInnerProductSpace
local notation "State" => Euclid3 × ℝ
variable {p : Poly}

variable {g : Flow p π} {θ : ℝ} (D : PhaseData g θ)

/-- The birth about which the physical launch set is open. -/
def mirrorCenter (θ μ : ℝ) : GCBirth := (circle θ,0,μ)

/-- The second mirror at the central energy is the specified point on the axis. -/
theorem center_state : D.state (π,2-cos θ,0) = (circle θ,0) := by
  have e : D.angle (π,2-cos θ,0) = θ := by
    simp only [angle,phaseAngle,D.left,D.right,cos_pi]
    ring
  exact Prod.ext ((D.spatial_zero π).trans (congrArg circle e))
    (by simp [state,velocity,phaseVelocity])

/-- Keep the central state when passing from the phase chart to physical variables. -/
theorem center_survives (hh : IsHarmonic p) (hp : Seed.Fits p)
    (h : D.TimeHorizon) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 ((0:ℝ),circle θ,(0:ℝ)),
      y.1 ≠ 0 → Survives p r C y.1 y.2 := by
  obtain ⟨C,hC,near⟩ := D.variable_phase hh hp h hr
  let P := fun y : ℝ × State => y.1 ≠ 0 → Survives p r C y.1 y.2
  have t : Tendsto (fun y : ℝ × ℝ × ℝ × Plane => (y.2.1,y.1,y.2.2))
      (𝓝 (0,π,2-cos θ,0)) (𝓝 (π,0,2-cos θ,(0:Plane))) :=
    continuousAt_snd.fst.prodMk_nhds (continuousAt_fst.prodMk_nhds continuousAt_snd.snd)
  obtain ⟨I,hi,S,hs,sub⟩ := mem_nhds_prod_iff.mp (t.eventually near)
  have im := D.state_open hh hp π (Filter.image_mem_map hs)
  rw [D.center_state] at im
  refine ⟨C,hC,?_⟩
  apply Filter.eventually_of_mem (prod_mem_nhds hi im)
  rintro ⟨ε,y⟩ ⟨he,x,hx,rfl⟩
  exact sub (show (ε,x) ∈ I ×ˢ S from ⟨he,hx⟩)

/-- The velocity scale associated with the birth moment at a fixed mass. -/
def speedScale (m : ℝ) (b : GCBirth) := √(b.2.2/m)

/-- Inverse of the exact velocity and moment scaling. -/
def normalized (m : ℝ) (b : GCBirth) : State := (b.1,b.2.1/speedScale m b)

theorem speedScale_cont (m : ℝ) : Continuous (speedScale m) := by
  unfold speedScale
  fun_prop

theorem normalized_near {m μ : ℝ} (hm : 0 < m) (hu : 0 < μ) :
    Tendsto (normalized m) (𝓝 (mirrorCenter θ μ)) (𝓝 (circle θ,(0:ℝ))) := by
  have cp : 0 < speedScale m (mirrorCenter θ μ) := Real.sqrt_pos.mpr (div_pos hu hm)
  have d : ContinuousAt (normalized m) (mirrorCenter θ μ) :=
    continuousAt_fst.prodMk (continuousAt_snd.fst.div
      (speedScale_cont m).continuousAt cp.ne')
  simpa [normalized,mirrorCenter] using d.tendsto

theorem scale_eq {m : ℝ} {b : GCBirth} (hm : 0 < m) (hb : 0 < b.2.2) :
    b = ((normalized m b).1,speedScale m b*(normalized m b).2,m*speedScale m b^2) := by
  have cp : 0 < speedScale m b := Real.sqrt_pos.mpr (div_pos hb hm)
  have e : speedScale m b ^ 2 = b.2.2/m := Real.sq_sqrt (div_pos hb hm).le
  simp only [normalized,mul_div_cancel₀ _ cp.ne',e,mul_div_cancel₀ _ hm.ne']

/-- A bound on the velocity scale gives a common time at arbitrary mass. -/
theorem scale_orbit_bound {m r c C ε K : ℝ} {x : Euclid3} {v : ℝ}
    (hm : 0 < m) (hc : 0 < c) (lt : c < K) (cp : 0 < C)
    (h : TubeOrbit p 1 (m*c*ε)⁻¹ r (C/(m*c*ε)^2) (x,v,1)) :
    TubeOrbit p m ε⁻¹ r (C/(K^3*m^2)/ε^2) (x,c*v,m*c^2) := by
  have kp := hc.trans lt
  have lim : C/(K^3*m^2)/ε^2 ≤ C/(m*c*ε)^2/c := by
    field_simp
    apply div_le_div_of_nonneg_right _ (sq_nonneg ε)
    exact (pow_lt_pow_left₀ lt hc.le (by norm_num : 3 ≠ 0)).le
  obtain ⟨γ,hγ,hv⟩ := h
  have d := hγ.moment_scale hm hc
  refine ⟨_,⟨d.1,fun t ht => d.2 t (Icc_subset_Icc_right lim ht)⟩,?_⟩
  intro t ht
  exact hv (c*t) ⟨mul_nonneg hc.le ht.1,by
    rw [mul_comm]; exact (le_div_iff₀ hc).mp (ht.2.trans lim)⟩

/-- A neighborhood of each prescribed positive moment at the central mirror
has the inverse-square orbit bound uniformly in inverse charge. -/
theorem center_control (hh : IsHarmonic p) (hp : Seed.Fits p)
    (h : D.TimeHorizon) {m μ r : ℝ} (hm : 0 < m) (hu : 0 < μ) (hr : 0 < r) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ᶠ b in 𝓝 (mirrorCenter θ μ),
      ∀ ε : ℝ, ε ≠ 0 → |ε| < η → TubeOrbit p m ε⁻¹ r (C/ε^2) b := by
  obtain ⟨C,cp,near⟩ := D.center_survives hh hp h hr
  let o := mirrorCenter θ μ
  let K := speedScale m o + 1
  have kc : speedScale m o < K := lt_add_one _
  have kp : 0 < K := lt_trans (Real.sqrt_pos.mpr (div_pos hu hm)) kc
  have t : Tendsto (fun y : ℝ × GCBirth =>
      (m*speedScale m y.2*y.1,normalized m y.2)) (𝓝 (0,o)) (𝓝 (0,circle θ,(0:ℝ))) := by
    have a : ContinuousAt (fun y : ℝ × GCBirth => m*speedScale m y.2*y.1) (0,o) :=
      (continuousAt_const.mul ((speedScale_cont m).continuousAt.comp continuousAt_snd)).mul
        continuousAt_fst
    exact (show Tendsto _ _ (𝓝 (0:ℝ)) by simpa using a.tendsto).prodMk_nhds
      ((normalized_near hm hu).comp continuousAt_snd)
  obtain ⟨I,hi,S,hs,sub⟩ := mem_nhds_prod_iff.mp (t.eventually near)
  obtain ⟨η,pos,ball⟩ := Metric.mem_nhds_iff.mp hi
  refine ⟨C/(K^3*m^2),η,by positivity,pos,?_⟩
  have up : ∀ᶠ b in 𝓝 o, speedScale m b < K :=
    (speedScale_cont m).continuousAt.eventually (gt_mem_nhds kc)
  have low : ∀ᶠ b in 𝓝 o, 0 < b.2.2 := continuousAt_snd.snd.eventually (lt_mem_nhds hu)
  filter_upwards [hs,up,low] with b hb ub lb ε ne small
  have sc : 0 < speedScale m b := Real.sqrt_pos.mpr (div_pos lb hm)
  have n : m*speedScale m b*ε ≠ 0 := by positivity
  have q : Survives p r C (m*speedScale m b*ε) (normalized m b) :=
    sub (show (ε,b) ∈ I ×ˢ S from ⟨ball (by simpa using small),hb⟩) n
  have s := scale_orbit_bound hm sc ub cp (q.orbit hh n)
  rw [← scale_eq hm lb] at s
  exact s

end PlasmaLean.Circular.Construction.Flow.PhaseData
