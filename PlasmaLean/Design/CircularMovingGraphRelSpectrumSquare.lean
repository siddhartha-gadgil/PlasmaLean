/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumPulse
public import PlasmaLean.Design.CircularMovingGraphVelocityAverageRestore

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime Channel InteriorLaw BoundedBox sources localize observe)
def clippedChannels (a : Channel → XP → ℂ) : Channel → XP → ℂ
  | none => a none
  | some none => a (some none)
  | some (some _) => 0

structure SquareBound (P C : ℝ) (f : XP → ℂ) : Prop where
  meas : Measurable f
  int : Integrable f (volume.prod (Average.ν P))
  sq : MemLp f 2 (volume.prod (Average.ν P))
  bound : (∫ w, ‖f w‖^2 ∂volume.prod (Average.ν P)) ≤ C

variable {P B C m : ℝ} {χ : Spacetime → ℂ} {φ : Space → ℝ} {ρ : ℝ → ℝ}

theorem compact_square (hm : 0 < m)
    (ct : ContinuousOn ρ (Ioi 0)) (pr : ∀ r > 0, 0 ≤ ρ r)
    (cf : ContDiff ℝ ∞ φ)
    (c : ContDiff ℝ ∞ χ) (kc : HasCompactSupport χ)
    {U : Set Spacetime} (sub : tsupport χ ⊆ U)
    {u : ℕ → XP → ℂ} {a : ℕ → Channel → XP → ℂ} {h : ℕ → ℝ}
    (ph : ∀ n, 0 < h n) (pB : 0 ≤ B)
    (bf : ∀ n, BoundedBox χ P B (u n)) (ab : ∀ n j, BoundedBox χ P B (clippedChannels (a n) j))
    (force : ∀ n l, SquareBound P C (localize χ (a n (some (some l)))))
    (law : ∀ n, InteriorLaw U P φ (Average.drift m) (u n) (a n) ρ (h n)) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∃ g : Lp ℂ 2 (volume : Measure Spacetime),
      Tendsto (fun n => ∫ x, ‖χ x * observe P φ (u (z n)) x - g x‖^2) atTop (𝓝 0) := by
  have cv : Continuous (Average.drift m) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.continuous.comp
      (continuous_const.prodMk (Average.continuous_V hm))
  obtain ⟨M,bd⟩ := Average.cutoff_bound cv c kc P B pB
  have bu := fun n => (bd (bf n) (ab n)).1
  have ba := fun n => (bd (bf n) (ab n)).2
  have off : ∀ n, ∀ w : XP, w.1 ∉ tsupport χ →
      localize χ (u n) w = 0 ∧ ∀ j, sources χ (Average.drift m) (u n) (a n) j w = 0 := by
    intro n w hw
    constructor
    · simp [Average.localize,image_eq_zero_of_notMem_tsupport hw]
    · rintro (_|j) <;> simp [sources,image_eq_zero_of_notMem_tsupport hw,
        fderiv_of_notMem_tsupport ℝ hw]
  have iu := fun n => (bu n).global kc (fun w hw => (off n w hw).1)

  have ia (n) (j : Channel) : SquareBound P (max (Average.size χ P * M^2) C)
      (sources χ (Average.drift m) (u n) (a n) j) := by
    rcases j with _|(_|l)
    · have b := (ba n none).global kc (fun w hw => (off n w hw).2 none)
      exact ⟨(ba n none).1,b.1,b.2.1,b.2.2.2.trans (le_max_left _ _)⟩
    · have b := (ba n (some none)).global kc (fun w hw => (off n w hw).2 (some none))
      exact ⟨(ba n (some none)).1,b.1,b.2.1,b.2.2.2.trans (le_max_left _ _)⟩
    exact ⟨(force n l).meas,(force n l).int,(force n l).sq,(force n l).bound.trans
      (le_max_right _ _)⟩
  have eq : ∀ ψ n x, observe P ψ (localize χ (u n)) x = χ x * observe P ψ (u n) x := by
    intro ψ n x
    simp only [Average.observe,Average.mode,Average.localize,Complex.real_smul,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p => mul_left_comm _ _ _)
  simp_rw [← eq φ]
  refine Average.restore (u := fun n => localize χ (u n)) cf (fun n => (bu n).1) (fun n => (iu n).1)
    (fun n => (iu n).2.1) (fun n => (iu n).2.2.2) ?_
  intro ψ d sp r pa away z
  have weak (n) : Average.WeakLaw P ψ (Average.drift m) (localize χ (u (z n)))
      (sources χ (Average.drift m) (u (z n)) (a (z n))) (Average.tests ρ (h (z n))) := by
    have w : InteriorLaw U P ψ (Average.drift m) (u (z n)) (a (z n)) ρ (h (z n)) :=
      fun b cb kb sb gg dw sw => law (z n) b cb kb sb gg dw (sw.trans sp)
    exact Average.InteriorLaw.localize w cv c kc sub ((bf (z n)).integrable kc) ((ab (z n) none).integrable kc)
  exact Average.jump_compact (h:=h ∘ z) (u:=fun n => Average.localize χ (u (z n))) (a:=fun n => sources χ (Average.drift m) (u (z n)) (a (z n))) (P:=P) ct pr pa away d hm (Average.drift_symbol m) Average.drift_frequency
    (fun n => ph (z n)) (fun n => (bu (z n)).1) (fun n => (iu (z n)).1)
    (fun n => (iu (z n)).2.1)
    (fun n j => (ia (z n) j).meas) (fun n j => (ia (z n) j).int) (fun n j => (ia (z n) j).sq)
    weak (fun n => (iu (z n)).2.2.2) (fun n => Finset.sum_le_sum fun j _ => (ia (z n) j).bound)
    (fun n => (iu (z n)).2.2.1) kc (fun n => Eventually.of_forall (off (z n)))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
