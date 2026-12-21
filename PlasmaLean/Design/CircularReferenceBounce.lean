/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPairBand
public import PlasmaLean.Design.CircularClockUpper
public import PlasmaLean.Theory.Circular.ScaledBounce
public import PlasmaLean.Theory.Circular.BounceVisit

/-! # The thermal reference bounce at the actual birth velocity -/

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

/-- Available kinetic energy per unit mass along a physical field line. -/
def available (B : Euclid3 → Euclid3) (m : ℝ) (b : GCBirth) (X : ℝ → Euclid3) (t : ℝ) :=
  (Kinetic.GCLittlejohn.hamiltonian m b.2.2 B b.1 b.2.1 - b.2.2 * ‖B (X t)‖)/m

/-- A periodic longitudinal orbit through this birth, on a magnetic
line inside the prescribed tube. The time variable is the model time. -/
def ReferenceBounce (B : Euclid3 → Euclid3) (m P r : ℝ) (b : GCBirth) : Prop :=
  ∃ (X : ℝ → Euclid3) (w : ℝ → ℝ) (l h t₀ : ℝ), l < h ∧ t₀ ∈ Icc l h ∧
    X t₀ = b.1 ∧ (∀ t ∈ Icc l h, B (X t) ≠ 0 ∧
      HasDerivAt X (w t • bhat B (X t)) t ∧ Metric.infDist (X t) mirrorAxis < r) ∧
    PeriodVisit (available B m b X) w l h P t₀ b.2.1

private theorem scaled_gap {m L : ℝ} {b : GCBirth} (hm : 0 < m) (hl : 0 < L)
    (hb : 0 < b.2.2) {x : ℝ × Plane}
    (e : hamiltonian p (normalized m b) = x.1) :
    available (L • target p) m (rescaleBirth L b) (fun t => linePosition g (t,x.2)) =
      fun t => speedScale m b ^ 2 * g.energyGap (t,x) := by
  have he := (height_normalized (p := p) hm hb).trans e
  have v := (div_eq_iff hb.ne').mp he
  have s : speedScale m b ^ 2 = b.2.2/m := Real.sq_sqrt (div_pos hb hm).le
  funext t
  have gap : g.energyGap (t,x) = x.1 - ‖target p (linePosition g (t,x.2))‖ := by
    simp [energyGap,strength,ray,field,linePosition]
  rw [available,rescaleBirth_energy hl,gap,s]
  unfold birthEnergy at v
  rw [v]
  simp only [rescaleBirth,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hl,
    ← mul_assoc,div_mul_cancel₀ _ hl.ne']
  ring

include D in
/-- One upper bound for the period multiplied by the velocity scale.
This bound is uniform in positive field amplitude. -/
theorem bounce_scale (hh : IsHarmonic p) (hp : Seed.Fits p)
    {r : ℝ} (hr : 0 < r) :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ y in 𝓝 (circle θ,(0:ℝ)),
      ∀ (m L : ℝ) (b : GCBirth), 0 < m → 0 < L → 0 < b.2.2 → normalized m b = y →
        ReferenceBounce (L • target p) m (P / speedScale m b) r (rescaleBirth L b) := by
  obtain ⟨M,mp,upper⟩ := D.phase_clock_upper
  refine ⟨2*π*M,by positivity,?_⟩
  rw [← D.center_state]
  apply Filter.Eventually.filter_mono (D.state_open hh hp π)
  rw [Filter.eventually_map]
  have snd : Tendsto Prod.snd (𝓝 (π,2-cos θ,(0:Plane))) (𝓝 (2-cos θ,(0:Plane))) :=
    continuousAt_snd
  filter_upwards [snd.eventually D.near,snd.eventually upper,snd.eventually
    (D.mirror_line hh hp),snd.eventually (D.line_close hh hp hr),D.energy_pullback π]
    with y near bound line close energy m L b hm hl hb state
  let x := y.2
  let t₀ := D.angle y
  let X := fun t => linePosition g (t,x.2)
  obtain ⟨lo,ll,rr,hi,eq,dg,pg,cw,pw,_⟩ := near
  have lt := ll.trans rr
  have mem : t₀ ∈ Icc (D.l x) (D.r x) := phase_mem lt y.1
  have e : hamiltonian p (normalized m b) = x.1 := by rw [state,energy]
  have at0 : X t₀ = b.1 := (congrArg Prod.fst state).symm
  refine ⟨X,g.flightWeight x,D.l x,D.r x,t₀,lt,mem,at0,?_,?_⟩
  · intro t ht
    obtain ⟨ne,d⟩ := line t ht
    rw [amplitude_bhat _ hl]
    have axis : circle t ∈ mirrorAxis :=
      ⟨t,⟨lo.le.trans ht.1,ht.2.trans hi.le⟩,rfl⟩
    exact ⟨smul_ne_zero hl.ne' ne,d,(Metric.infDist_le_dist_of_mem axis).trans_lt (close t ht)⟩
  have base := bounded_bounce (f := fun t => g.energyGap (t,x)) lt eq dg pg cw pw bound
  have sc : 0 < speedScale m b := Real.sqrt_pos.mpr (div_pos hb hm)
  have scaled := base.scale sc
  rw [← scaled_gap (g := g) hm hl hb e] at scaled
  apply scaled.visit mem
  unfold available
  change _ = (_ - _ * ‖(L • target p) (X t₀)‖)/m
  rw [at0]
  simp only [Kinetic.GCLittlejohn.hamiltonian,rescaleBirth,add_sub_cancel_right]
  field_simp

end PlasmaLean.Circular.Construction.Flow.PhaseData
