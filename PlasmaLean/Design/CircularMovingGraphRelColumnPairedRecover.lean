/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedRegion
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedPrincipalLaunch

/-! # Eliminating both smoothing widths in the inverse cube estimate -/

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
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Absorption

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {W W' : ℝ → Y × Y → ℝ} {η P₀ L₀ α a b : ℝ} {S : Set Y}
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}

open Translate

variable {rate : Fin 6 → ℝ} {χ : Y → ℝ} {b₀ : ScalePath} {v : ℝ → ℝ}
    {C Z₀ : ℝ}

def PairedBound (Q : Fin 6 → ℝ × ℝ → Space → ℝ) (i : Fin 6) (α η P₀ L₀ C : ℝ)
    (W W' : ℝ → Y × Y → ℝ) :=
  -initialIntegral l r₀ Z i η W ≤ rawIntegral r Q i α η W W' +
    (C + 3 * base α L₀ (fieldBound i e M P D T par) P₀ * total T W)

theorem recover (test : Test T η P₀ L₀ S W W') (i : Fin 6)
    (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (p : 0 < rate i) (law : ∀ s, 0 < s → angle i s = rate i/s^3)
    (s : η ≤ 1) (g : Energy.Regular r rate (tsupport χ) b₀)
    (k : IsCompact (tsupport χ))
    (h : Energy.SecondWithin r C χ v rate b₀)
    (z : ∀ t ∈ Icc 0 T, ∀ x, W t x ≠ 0 → |x.1.1| ≤ Z₀)
    (pl : ∀ y : Y, |y.1| ≤ Z₀+1 → η ≤ ‖y.2‖ → ‖y.2‖ ≤ P₀+1 → χ y = 1)
    (u : Dominated T η v W) :
    PairedBound r Q i (rate i) η P₀ L₀ (197*C) W W' := by
  obtain ⟨m,o⟩ := test.enlarge s z pl u
  exact estimate_limit r test i src p law s g k h m o (test.launch_limit r.pt.le l r₀ Z i b₀)
    (test.principal_limit r src i _ b₀)

theorem both_bounds (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (rate : Fin 6 → ℝ) (p : ∀ i, 0 ≤ rate i)
    (law : ∀ i s, 0 < s → angle i s = rate i/s^3)
    (cap : 0 ≤ P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (i : Fin 6), 0 < rate i →
      ∀ {η L₀ S W W'}, Test T η P₀ L₀ S W W' → η ≤ 1 →
      (Dominated T η (w ε) W ∨ Dominated T η (fun _ => 1) W) →
      PairedBound r Q i (rate i) η P₀ L₀ (C * (1 + log (1/ε))) W W' := by
  obtain ⟨F,fp,u⟩ := Energy.uniform_second r rate p law
    (by linarith : 1 ≤ P₀+1)
  have t := Energy.transferFactor_pos
  refine ⟨197*(Energy.transferFactor*F),by positivity,?_⟩
  intro ε pe le i h η L₀ S W W' test s v
  have a := (test.band 0 ⟨le_rfl,r.pt.le⟩).width
  obtain ⟨Z₀,z⟩ := test.normal
  obtain ⟨_,χ,b₀,c,_,pl,_,g,_,_,w₁,w₂⟩ := u ε pe le (Z₀+1) η a
  rw [mul_assoc (197:ℝ),mul_assoc Energy.transferFactor]
  rcases v with v|v
  · exact recover r test i src h (law i) s g c.compact.isCompact w₁ z pl v
  exact recover r test i src h (law i) s g c.compact.isCompact w₂ z pl v

end Absorption

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
