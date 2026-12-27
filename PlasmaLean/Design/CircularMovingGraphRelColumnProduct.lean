/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnProductLaw
public import PlasmaLean.Design.CircularMovingGraphRelColumnLift

/-! # Identification of the kinetic law for a two-sided auxiliary launch -/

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
open Kernel.Local.Reaction Planar

variable {T M N P R W D b Z e S L C : ℝ} {t δ h : ℕ → ℝ}
    {angle : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (angle i)}
    {p : 0 ≤ T} {k : ℕ → MaxwellGroup.Kernel}
    {x₀ : Total} {u : ℕ → History T} {f : ℕ → ℝ → Total}
    {H : ℝ → Space} {v : MemLp (traceField axis W H) 2 volume}
    {s : Transfer.Sensors} {par : Parameters} {F : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {z φ : ℕ → ℕ} {g : Fin 6 → Spacetime → Space → ℝ}
    {l r : Seed (charges e)} {Y : Screen} {d : Calibrated}
    {a : Source (charges e) T (par.loss + Transfer.Sensors.shift par) M N P
      (Mild.combined par (s.theta d) (s.gain d par))}
    {Hm Hp : Space}


theorem sample_product
    (run : ∀ n, Model masses (charges e) masses_pos (k n) p noField axis W
      (par.loss + Transfer.Sensors.shift par +(δ n)⁻¹) M N P R (a.gain hr (δ n)) x₀ (RelBackground.coilState v) (u n) (f n))
    (unit : ∀ n, (k n).UnitAt (h n)) (small : ∀ n, h n ≤ 1)
    (pd : ∀ n, 0 < δ n)
    (w : ∀ n, Stop (charges e) (E (k n) p (u n)) (R+T) P T L (t n))

    (start : Start (charges e) M P R x₀)
    (lim : Tendsto t atTop (𝓝 S))
    (sample : Pulse.Sample t f S L C (fun _ => 0) s par F z g)
    (box : M+T*N ≤ s.v.M) (fuel : M ≤ par.A)
    (fast : s.w.χ = Rel.Transfer.Window.alphaGate)
    (plateau : ∀ y ∈ closedBall (0:Space) L, s.v.χ y = 1)
    (δlim : Tendsto δ atTop (𝓝 0)) (sg : Pulse.Sample.Singular L angle)
    (shrink : Tendsto h atTop (𝓝 0))
    (bd : ∀ y, ‖H y‖ ≤ D) (tangent : ∀ y, H y 2 = 0)
    (step : ∀ y, H y = if y < 0 then Hm else Hp)
    (wide : (R+T+T+1)+T+2+2*(R+T+T+1) ≤ W)
    (pr : 0 ≤ R) (room : b+1 ≤ R+T) (mono : StrictMono φ)
    (conv : TendstoLocallyUniformly
      (fun n => stopField (run ((z ∘ φ) n)).signal (t ((z ∘ φ) n))) Y atTop)
    {J : ℝ × ℝ → Space}
    (id : ∀ᵐ x ∂Planar.slab S, Y x = (Line.electric 0 J x,Line.magnetic 0 J x)) :
    ∀ y ∈ Ioo 0 S, ProductLaw 2 b y e L d par (fun i p => angle i ‖p‖)
      (fun x => Line.electric H J (x.1,x.2 2))
      (fun x => Line.magnetic H J (x.1,x.2 2)) (atPoint x₀) g := by
  intro y hy
  have c := lifted_fields (ρ := fun n => par.loss + Transfer.Sensors.shift par + (δ n)⁻¹)
    (G := fun n => a.gain hr (δ n)) (x₀ := fun _ => x₀) (k := k) (u := u)
    (f := f) run unit small tangent step wide shrink (sample.mono.comp mono)
    (fun n => (w n).le) lim conv id pr room hy.2
  refine product_law (src := fun n => a.prefix (w n).le) (p := fun n => (w n).pos.le)
    (M := fun _ => M) (N := fun _ => N) (Q := fun _ => P) (hr := hr)
    (D := fun n => E (k n) p (u n)) (H := fun n => B (k n) p noField (u n))
    sample (fun n => (run n).path _ _) ?_ ?_ fast plateau pd δlim sg hy mono c ?_
  · exact fun n _ ht => ((run n).uniform_box (Icc_subset_Icc_right (w n).le ht)).mono box
  · intro n y hy
    filter_upwards [(run n).fuel (pd n) start y (Icc_subset_Icc_right (w n).le hy)] with v u i
    exact ⟨(u i).1,(u i).2.trans fuel⟩
  refine ⟨ceiling (charges e) M N D L T,?_⟩
  filter_upwards [sample.reach y hy.2] with n hn x hx
  have j := (run n).bound (unit n) (small n) tangent wide bd start pr (pd n) (w n)
    (Icc_subset_Icc_right hn (Ioc_subset_Icc_self hx.1))
    (closedBall_subset_closedBall room (ball_subset_closedBall hx.2))
  exact max_le j.1 j.2

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
