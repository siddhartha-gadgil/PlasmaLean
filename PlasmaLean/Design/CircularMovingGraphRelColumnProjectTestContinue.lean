/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnProjectTestKinetic
public import PlasmaLean.Design.CircularMovingGraphRelColumnContinue
public import PlasmaLean.Design.CircularMovingGraphRelColumnLimit

/-! # Continuation of the physical reference from stopped kinetic limits -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {T ρ M N P R W D b Z e S L C : ℝ} {t δ h : ℕ → ℝ}
    {G : ℝ → Cell → Cell} {a : Source (charges e) T ρ M N P G}
    {angle : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (angle i)}
    {p : 0 ≤ T} {k : ℕ → MaxwellGroup.Kernel}
    {x₀ : Total} {u : ℕ → History T} {f : ℕ → ℝ → Total}
    {H : ℝ → Space} {v : MemLp (traceField axis W H) 2 volume}
    {s : Transfer.Sensors} {par : Parameters} {F : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {z φ : ℕ → ℕ} {g : Fin 6 → Spacetime → Space → ℝ}
    {l r : Seed (charges e)} {Y : Screen} {d : Calibrated} {rate : Fin 6 → Space → ℝ}

/-- The energy estimate on the very same phase limit rules out every
premature momentum stop. Its kinetic law holds on all interior prefixes
of the prescribed pulse without assuming an endpoint trace. -/
theorem sample_continue
    (run : ∀ n, Model masses (charges e) masses_pos (k n) p noField axis W
      (ρ+(δ n)⁻¹) M N P R (a.gain hr (δ n)) x₀ (RelBackground.coilState v) (u n) (f n))
    (unit : ∀ n, (k n).UnitAt (h n)) (small : ∀ n, h n ≤ 1)
    (pd : ∀ n, 0 < δ n)
    (w : ∀ n, Stop (charges e) (E (k n) p (u n)) (R+T) P T L (t n))
    (sl : Slab axis T b W x₀ (RelBackground.coilState v) noField)
    (lim : Tendsto t atTop (𝓝 S)) (ps : 0 < S)
    (sample : Pulse.Sample t f S L C (fun _ => 0) s par F z g)
    (lp : P < L) (f₁ : Fits l M P) (f₂ : Fits r M P)
    (launchData : ⇑x₀ =ᵐ[Species.ν] init l r axis R Z)
    (me : Measurable H) (bd : ∀ y, ‖H y‖ ≤ D) (tangent : ∀ y, H y 2 = 0)
    (pz : 0 ≤ Z) (span : Z+10+2*T ≤ b) (space : b+T+3+2*(b+1) ≤ R)
    (wide : (R+T+T+1)+T+2+2*(R+T+T+1) ≤ W)
    (mono : StrictMono (z ∘ φ))
    (conv : TendstoLocallyUniformly
      (fun n => stopField (run ((z ∘ φ) n)).signal (t ((z ∘ φ) n))) Y atTop)
    (id : ∀ y ∈ Ico 0 S, ∀ᵐ x : ℝ, Y (y,x) =
      (Line.electric 0 (Kinetic.current e L (linePhase b g)) (y,x),
       Line.magnetic 0 (Kinetic.current e L (linePhase b g)) (y,x)))
    (law : ∀ y ∈ Ioo 0 S, ProductLaw 2 b y e L d par rate
      (fun x => Line.electric H (Kinetic.current e L (linePhase b g)) (x.1,x.2 2))
      (fun x => Line.magnetic H (Kinetic.current e L (linePhase b g)) (x.1,x.2 2))
      (atPoint x₀) g)
    (large : P+‖charges e‖*(D+Kinetic.ceiling e (launchCeiling l r+D^2/2)
      (3899*par.rate) T+1)*T < L) :
    S = T ∧
    (∀ y ∈ Ioo 0 T, Kinetic.Tested y e L d par rate
      (Line.electric H (Kinetic.current e L (linePhase b g)))
      (Line.magnetic H (Kinetic.current e L (linePhase b g))) (lineLaunch l r Z) (linePhase b g)) ∧
    (∀ y ∈ Ioo 0 T, Kinetic.Bounds y C L par (lineLaunch l r Z) (linePhase b g)) ∧
    ∀ᶠ n in atTop, t ((z ∘ φ) n) = T ∧
      budget (charges e) (E (k ((z ∘ φ) n)) p (u ((z ∘ φ) n))) (R+T) P (t ((z ∘ φ) n)) < L := by
  have le : S ≤ T := le_of_tendsto lim (Eventually.of_forall fun n => (w n).le)
  have symm (n) (y : ℝ) (hy : y ∈ Icc 0 (t n)) : Parallel (f n y) b := by
    intro y' eq l
    have d := sl.parallel (unit n) (small n) (pd n) (run n)
      (Icc_subset_Icc_right (w n).le hy) y' eq l
    exact d.mono fun _ a h => a (closedBall_subset_closedBall (by linarith : b ≤ b+3) h)
  have off (n) (y : ℝ) (hy : y ∈ Icc 0 (t n)) :=
    ((run n).normal (pd n) (init_out launchData) pz axis_norm
      (Icc_subset_Icc_right (w n).le hy)).1
  have actual (y : ℝ) (hy : y ∈ Ioo 0 S) : Kinetic.Tested y e L d par rate
      (Line.electric H (Kinetic.current e L (linePhase b g)))
      (Line.magnetic H (Kinetic.current e L (linePhase b g))) (lineLaunch l r Z) (linePhase b g) :=
    sample_kinetic sample symm off (by linarith) (by linarith) (by linarith)
      launchData (Ioo_subset_Icc_self hy) (law y hy) (ae_of_all _ fun _ _ => ⟨rfl,rfl⟩)
  have bounds (y : ℝ) (hy : y ∈ Ioo 0 S) :=
    sample_bounds sample symm f₁ f₂ lp.le Z hy.2.le
  obtain ⟨eq,strict⟩ := kinetic_continue
    (k:=k ∘ (z ∘ φ)) (u:=u ∘ (z ∘ φ)) (f:=f ∘ (z ∘ φ)) (x₀:=fun _ => x₀)
    (ρ:=fun n => ρ+(δ ((z ∘ φ) n))⁻¹) (G:=fun n => a.gain hr (δ ((z ∘ φ) n)))
    (h:=h ∘ (z ∘ φ)) (S:=t ∘ (z ∘ φ))
    (fun n => run ((z ∘ φ) n)) (fun n => unit ((z ∘ φ) n)) (fun n => small ((z ∘ φ) n))
    tangent bd wide (fun n => w ((z ∘ φ) n)) (lim.comp mono.tendsto_atTop) conv ps
    actual bounds ⟨me,bd⟩ (lineLaunch_energy l r Z) (launchCeiling_nonneg _ _)
    (lineLaunch_neutral _ _ _) (fun y hy => id y ⟨hy.1.le,hy.2⟩) large
  exact ⟨eq,fun y hy => actual y (eq.symm ▸ hy),fun y hy => bounds y (eq.symm ▸ hy),strict⟩

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
