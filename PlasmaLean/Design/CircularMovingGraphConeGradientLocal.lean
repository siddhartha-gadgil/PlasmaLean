/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphConeGradientPeak

/-! # Direct peak comparison for mollified planar gradients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Cone
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

variable {T C : ℝ} {d : Box} {g : ℝ → ℝ}

def NormalTest (T : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ z, ρ z ∈ Icc 0 1) ∧
  (∀ z, |z| ≤ T → ρ z = 1) ∧ (∀ z, T+2 ≤ |z| → ρ z = 0)

theorem normal_test (pt : 0 ≤ T) : ∃ ρ, NormalTest T ρ := by
  let b : ContDiffBump (0:ℝ) := ⟨T+1,T+2,by linarith,by linarith⟩
  refine ⟨b,b.contDiff,b.hasCompactSupport,fun z => ⟨b.nonneg,b.le_one⟩,?_,?_⟩
  · intro z hz
    apply b.one_of_mem_closedBall
    simpa [b] using (by linarith : |z| ≤ T+1)
  intro z hz
  apply b.zero_of_le_dist
  simpa [b] using hz

def LocalMass (T : ℝ) (d : Box) (g : ℝ → ℝ) : Prop :=
  ∀ ρ χ, NormalTest T ρ → TangentTest χ →
    WeakMass T (fun t => ∫ z, ρ z * ∫ x, χ x * d.val t z x) g

theorem LocalMass.weak (w : LocalMass T d g) (time : 0 ≤ T) (wd : d.Wedge T) :
    WeakMass T d.mass g := by
  obtain ⟨ρ,h⟩ := normal_test time
  apply WeakMass.of_compact wd
  intro χ tc ψ c k p
  refine le_trans (le_of_eq ?_) (w ρ χ h tc ψ c k p)
  apply integral_congr_ae
  filter_upwards [wd,ae_restrict_mem measurableSet_Icc] with t d₀ ht
  apply congrArg (fun z => ψ t*z)
  apply integral_congr_ae
  filter_upwards [d₀] with z hz
  rw [d.clip_column tc]
  by_cases i : |z| ≤ T
  · rw [h.2.2.2.1 z i,one_mul]
  have e : (∫ x, χ x * d.val t z x) = 0 :=
    integral_eq_zero_of_ae ((hz (ht.2.trans_lt (lt_of_not_ge i))).mono fun x hx =>
      by simp [hx])
  rw [e,mul_zero]

theorem spherical_local {T L C : ℝ} (a d h : Box) (e : ℕ → Box)
    (time : 0 ≤ T) (base : 1 ≤ L) (weight : (∫ x, beta x) ≤ L)
    (box : (∫ x, beta x)*d.bound ≤ L)
    (wa : a.Wedge T) (wd : d.Wedge T) (wh : h.Wedge T) (we : ∀ n, (e n).Wedge T)
    (pc : 0 ≤ C) (ordinary : LocalMass T d (fun t => C*d.mass t + C*a.peak t))
    (singular : ∀ n, LocalMass T (e n) (fun t => C*(e n).mass t + C*scale n*a.peak t))
    (cut : ∀ n, ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ᵐ z : ℝ, ∀ᵐ x,
      h.val s z x ≤ L*(e n).val s z x + L*cutoff n)
    (field : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ z : ℝ, ∀ᵐ x,
      a.val t z x ≤ L * retarded (packet d a h t) t z x) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ z, ∀ᵐ x,
      a.val t z x = 0 ∧ d.val t z x = 0 ∧ h.val t z x = 0 ∧ ∀ n, (e n).val t z x = 0 := by
  exact spherical_peak a d h e time base weight box wa wd wh we pc
    (ordinary.weak time wd) (fun n => (singular n).weak time (we n)) cut field

end PlasmaLean.Circular.Construction.Flow.Persist.Cone
