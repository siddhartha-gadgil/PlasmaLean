/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnControl
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeak
public import PlasmaLean.Design.CircularMovingGraphRelColumnDescentStopped

/-! # Simultaneous identification of the driven fields at a fixed column -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Average (Spacetime)
open Kernel.Local.Reaction

variable {T ρ M N P R W D b Z e S L C : ℝ} {t δ h : ℕ → ℝ}
    {G : ℕ → ℝ → Cell → Cell} {a : ∀ n, Source (charges e) T ρ M N P (G n)}
    {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)}
    {p : 0 ≤ T} {k : ℕ → MaxwellGroup.Kernel}
    {x₀ : ℕ → Total} {u : ℕ → History T} {f : ℕ → ℝ → Total}
    {H : ℝ → Space} {v : MemLp (traceField axis W H) 2 volume}
    {s : Transfer.Sensors} {par : Parameters} {F : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {z : ℕ → ℕ} {g : Fin 6 → Spacetime → Space → ℝ}
    (r : ∀ n, Model masses (charges e) masses_pos (k n) p noField axis W
      (ρ+(δ n)⁻¹) M N P R ((a n).gain hr (δ n)) (x₀ n) (RelBackground.coilState v) (u n) (f n))
    (unit : ∀ n, (k n).UnitAt (h n)) (small : ∀ n, h n ≤ 1)
    (pd : ∀ n, 0 < δ n)
    (w : ∀ n, Stop (charges e) (E (k n) p (u n)) (R+T) P T L (t n))
    (sl : ∀ n, Slab axis T b W (x₀ n) (RelBackground.coilState v) noField)
    (lim : Tendsto t atTop (𝓝 S))
    (sample : Pulse.Sample t f S L C (fun _ => 0) s par F z g)

include r unit small pd w sl lim sample

theorem sample_symmetric : Symmetric S b L g := by
  refine Symmetric.of_stops (f:=f ∘ z) sample.bound sample.allTimes ?_
    (lim.comp sample.mono.tendsto_atTop) ?_
  · intro i n
    have zero (x : Spacetime) : Pulse.move 0 x = x :=
      show x + (0:Spacetime) = x from add_zero _
    have e : centered F (fun _ => 0) z i n = F i (z n) := by funext x; rw [centered,zero]
    rw [e]
    exact sample.represents i (z n)
  intro n y hy v' eq l
  have d := (sl (z n)).parallel (unit _) (small _) (pd _) (r _)
    (Icc_subset_Icc_right (w (z n)).le hy) v' eq l
  exact d.mono fun _ a h => a (closedBall_subset_closedBall (by linarith : b ≤ b+3) h)

variable (shrink : Tendsto h atTop (𝓝 0)) (pz : 0 ≤ Z) (span : Z+10+2*T ≤ b)
    (off : ∀ n, ∀ᵐ y ∂ν, y.1 ∉ band axis R Z → x₀ n y = 0)

include shrink pz span off

theorem sample_weak : WeakCurrent (fun n => (r (z n)).signal)
    (Planar.Kinetic.current e L (linePhase b g)) S := by
  let A := max C (M+T*N)
  have pos : 0 ≤ A := (add_nonneg (a 0).safe.start.le
    (mul_nonneg p (a 0).safe.growth)).trans (le_max_right _ _)
  have box (i) : Pulse.LimitBox A (g i) := ⟨(sample.bound i).1,fun x y =>
    Icc_subset_Icc_right (le_max_left _ _) ((sample.bound i).2 x y)⟩
  have sym := sample_symmetric r unit small pd w sl lim sample
  refine weak_signal (T:=fun _ => T) (ρ:=fun _ => ρ) (M:=fun _ => M) (N:=fun _ => N)
    (P:=fun _ => P) (δ:=δ ∘ z) (h:=h ∘ z) (G:=G ∘ z) (a:=fun n => a (z n))
    (hr:=hr) (p:=fun _ => p) (k:=k ∘ z) (D:=fun _ => noField)
    (x₀:=x₀ ∘ z) (u₀:=fun _ => RelBackground.coilState v) (u:=u ∘ z) (f:=f ∘ z)
    (fun n => r (z n)) (fun n => sl (z n)) (fun n => unit _) (fun n => small _)
    (shrink.comp sample.mono.tendsto_atTop) (fun _ => pd _) pz (fun _ => span)
    (fun _ => off _) pos ?_ ?_ sym box
  · intro x hx
    filter_upwards [sample.mono.tendsto_atTop.eventually (sample.reach x hx.2)] with n hn y hy
    have q := Icc_subset_Icc_right hn hy
    have b := Icc_subset_Icc_right (w (z n)).le q
    refine ⟨b,?_,sample.cap _ _ q⟩
    exact ((r (z n)).uniform_box b).mono (le_max_right _ _)
  simpa only [zero_add,Function.comp_apply] using sample.moments masses (charges e) masses_pos

variable (start : ∀ n, Start (charges e) M P R (x₀ n))
    (tangent : ∀ y, H y 2 = 0) (bd : ∀ y, ‖H y‖ ≤ D)
    (wide : (R+T+T+1)+T+2+2*(R+T+T+1) ≤ W)
    (space : b ≤ R) (sg : Pulse.Sample.Singular L rate) (pl : P ≤ L)

include start tangent bd wide space sg pl

/-- The driven fields are extracted inside the given kinetic subsequence.
All slice identities and the transverse symmetry use its original phase limit. -/
theorem sample_limit :
    Symmetric S b L g ∧
    ∃ (Y : Screen) (φ : ℕ → ℕ), StrictMono φ ∧ StrictMono (z ∘ φ) ∧
      (∃ K, LipschitzWith K Y) ∧
      TendstoLocallyUniformly (fun n => stopField (r ((z ∘ φ) n)).signal (t ((z ∘ φ) n))) Y atTop ∧
      (∀ x, Y x = Y (stopPoint S x)) ∧
      (∀ s ∈ Ico 0 S, ∀ᵐ x : ℝ, Y (s,x) =
        (Planar.Line.electric 0 (Planar.Kinetic.current e L (linePhase b g)) (s,x),
         Planar.Line.magnetic 0 (Planar.Kinetic.current e L (linePhase b g)) (s,x))) ∧
      (∀ᵐ x ∂Planar.slab S, Y x =
        (Planar.Line.electric 0 (Planar.Kinetic.current e L (linePhase b g)) x,
         Planar.Line.magnetic 0 (Planar.Kinetic.current e L (linePhase b g)) x)) ∧
      ∀ (y : ℕ → ℝ) (x : ℝ), Tendsto y atTop (𝓝 x) →
        Tendsto (fun n =>
          (Planar.Line.electric 0 (r ((z ∘ φ) n)).signal (t ((z ∘ φ) n),y n),
           Planar.Line.magnetic 0 (r ((z ∘ φ) n)).signal (t ((z ∘ φ) n),y n)))
          atTop (𝓝 (Y (S,x))) := by
  have pr : 0 ≤ R := by linarith
  obtain ⟨B₀,pos,pay⟩ := mode_majorant (slopeBound masses_pos (charges e) sg T ρ M N
    (2*ceiling (charges e) M N D L T))
  have pref (n) := (r n).control (unit n) (small n) tangent wide bd (start n) pr
    (pd n) (w n) (sl n) (off n) pz span space sg pl pos pay
  have sa := (norm_nonneg _).trans ((pref 0).size 0 ⟨le_rfl,(w 0).pos.le⟩ 0)
  have weak := sample_weak r unit small pd w sl lim sample shrink pz span off
  have v := (linePhase_box (b:=b) sample.bound).bounded e L
  obtain ⟨Y,φ,a',l,c,d,j,h',endpt⟩ := identified_compact (u:=t ∘ z)
    (fun n => pref (z n)) (lim.comp sample.mono.tendsto_atTop) weak v
    (fun n => (w (z n)).pos.le) sa pos
  exact ⟨sample_symmetric r unit small pd w sl lim sample,Y,φ,a',sample.mono.comp a',
    ⟨_,l⟩,c,d,j,h',endpt⟩

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
