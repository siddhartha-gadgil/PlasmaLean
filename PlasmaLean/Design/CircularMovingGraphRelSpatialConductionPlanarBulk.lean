/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarMark

/-! # Strong kinetic convergence at a fixed point of a corrected face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}
open Rel.Transfer (Sensors)
open Fields MaxwellGroup RelJump CoilControl
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open Pulse.Discrepancy.Comparison SheetRun
open PlanarCap (insidePlane)
open scoped NNReal

variable {amp Λ δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
    {s : Sensors} {T₀ P₀ R₀ N Q τ b c : ℝ} {p₀ : 0 ≤ T₀}
    {meas : ∀ i, Measurable (angle i)}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9} {q : AnglePoint}

open PlanarCap Pulse
open Rel.Transfer.Sensors (shift)
variable {p : Space} {I O : Set Space} {B : ℝ → Space} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A+T₀*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F} {S C₀ : ℝ}


/-- Joint limit of expanding, regularized wall runs. The height `S`
is attained on every fixed shorter interval, as in the stopped-run
comparison. The preparation error tends to zero simultaneously. -/
structure Expanding
    (r : ∀ n, StoppedRun w.v w.H x y e T₀ p₀ par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
      (Λ n) (k n) meas (δ n) (amp n))
    (ε : ℕ → ℝ) (α : Fin 6 → ℝ) (S M P : ℝ) : Prop where
  bounds : ∃ C₀, LaunchCap.Bounds w.v w.H C₀
  pos : 0 < T₀
  momentum : Q < L
  growing : Tendsto Λ atTop atTop
  positive : ∀ n, 0 < Λ n
  unit : ∀ n, (k n).UnitAt (ε n)
  thin : ∀ n, ε n ≤ 1
  lim : Tendsto ε atTop (𝓝 0)
  small : ∀ n, 0 < δ n
  dl : Tendsto δ atTop (𝓝 0)
  decay : Tendsto amp atTop (𝓝 0)
  mem : MemLp w.H 2 volume
  power : ∀ i, 0 ≤ α i
  law : angle = fun i s => α i/s^3
  fl : L ≤ F
  settings : Settings (Sensors.radial _ d₀ F hi) par M P L c
  cx : (inventory x).Cover M P
  cy : (inventory y).Cover M P
  pl : 0 < L
  reach : ∀ s < S, ∀ᶠ n in atTop, s ≤ (r n).time

variable {r : ∀ n, StoppedRun w.v w.H x y e T₀ p₀ par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
      (Λ n) (k n) meas (δ n) (amp n)}
    {u : Realization T e M P D Z L w.a.p par angle B l r₀}

theorem Expanding.subseq (ex : Expanding r ε α S M P)
    {z : ℕ → ℕ} (hm : StrictMono z) :
    Expanding (Λ := Λ ∘ z) (δ := δ ∘ z) (amp := amp ∘ z) (k := k ∘ z)
      (fun n => r (z n)) (ε ∘ z) α S M P := by
  have g := hm.tendsto_atTop
  exact ⟨ex.bounds,ex.pos,ex.momentum,ex.growing.comp g,fun n => ex.positive (z n),
    fun n => ex.unit (z n),fun n => ex.thin (z n),ex.lim.comp g,fun n => ex.small (z n),
    ex.dl.comp g,ex.decay.comp g,ex.mem,ex.power,ex.law,ex.fl,ex.settings,ex.cx,ex.cy,ex.pl,
    fun t h => g.eventually (ex.reach t h)⟩

/-- This extraction compares to a prescribed nonlinear solution.
The center is fixed in the undilated geometry, with prescribed sides
and orientation. No uniqueness of the column construction is assumed. -/
theorem Expanding.bulk (ex : Expanding r ε α S M P)
    (m : Marked w p I O) {a : Coordinates}
    (ref : SheetRun.Ready r p 0 I O a u)
    (pair : PressureStep x y l r₀) (short : T ∈ Ioo 0 S) (ten : T ≤ 10)
    (length : 2*T+2 ≤ Z) :
    ∃ G z g, Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L
      (stopBudget par T₀ N) (mark Λ p) (Sensors.radial _ d₀ F hi) par G z g ∧
    ∃ ι : ℕ → ℕ, StrictMono ι ∧ SheetRun.Bulk r a u G (mark Λ p) z ι := by
  obtain ⟨C₀,bd⟩ := ex.bounds
  obtain ⟨ct,pr,sg⟩ := cube_rates ex.power ex.law L
  obtain ⟨Y,z,g,s⟩ := StoppedRun.sample bd r ex.unit ex.thin ct pr ex.small ex.pl
    (short.1.trans short.2) ex.reach (mark Λ p)
  refine ⟨Y,z,g,s,?_⟩
  have growth := ex.growing.comp s.mono.tendsto_atTop
  have arrival := at_mark growth p
  obtain ⟨si,so⟩ := m.sides growth
  have ini := fun n => (r (z n)).nominal
  have part := Perturb.Near.shift_limit (D := fun _ => univ) (δ := amp ∘ z)
    (w := fun n => (r (z n)).base) (w' := fun n => (r (z n)).w)
    (R := fun n => Λ (z n) * R₀) (fun n => (r (z n)).relative)
    (ex.decay.comp s.mono.tendsto_atTop) (fun n => (ini n).1.1) (particle_eq si so ini)
  have field := magnetic_limit w.v w.H (fun _ _ => w.field_continuous.continuousAt)
    bd growth (z := p) (w := 0) tendsto_const_nhds tendsto_const_nhds si so ini
  have cf (n) : par.A+(r n).time*N ≤ stopBudget par T₀ N :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (r n).le (r n).source.safe.growth) _).trans
      (le_max_left _ _)
  have wave : ∀ t ∈ Ioo 0 S, ∀ b' R',
      ∃ V : MaxwellGroup.State, (∀ᵐ y, y ∈ ball b' (R'+1+t) →
        V y = launchProfile w.v w.H p I O y) ∧
      Pulse.Response (fun n => (r n).pos.le) k (fun n => prefixHistory (r n).le (r n).u)
        (mark Λ p) z b' R' t V (Pulse.sourceMoment masses (charges e) L g) := by
    intro t ht b' R'
    obtain ⟨V,j,i⟩ := field b' (R'+1+t)
    refine ⟨V,j,?_⟩
    exact s.response (M:=fun _ => par.A) (b₀:=b') (r:=R') (V:=V)
      (src:=fun n => (r n).source.prefix (r n).le) (N:=fun _ => N)
      (ρ:=fun _ => par.loss + shift par) (P:=fun _ => Q) (R:=fun n => Λ n * R₀)
      (δ:=δ) (p:=fun n => (r n).pos.le) (D:=fun n => (r n).D)
      (x:=fun n => (r n).w) (Y:=fun n => (r n).u₀)
      (u:=fun n => prefixHistory (r n).le (r n).u) (fun n => (r n).pulse)
      (Ioo_subset_Ico_self ht) ex.unit ex.lim cf i
  refine ref.observe bd w.wall ex.pos ex.momentum sg ex.growing ex.positive ex.unit
    ex.lim ex.small ex.dl ex.mem w.field_continuous.continuousAt arrival s si so part short.2
    (wave T short) ex.power ex.law ex.fl length ?_ pair ten ex.settings.hc ex.settings.hq
    ex.cx ex.cy ex.pl.le ex.settings.hl
  obtain ⟨i,j⟩ := Sample.initial_sets m.pattern
  refine StoppedRun.dynamics r s sg ex.small ex.dl i j part ?_ (fun t ht b' R' _ => wave t ht b' R')
  intro A _ b' R' _
  exact Transport.Background.translated (Λ := Λ ∘ z)
    (k := k ∘ z) (ε := ε ∘ z) ex.mem growth arrival w.field_continuous.continuousAt
    (fun n => ex.unit (z n)) (ex.lim.comp s.mono.tendsto_atTop)
    (fun n => (r (z n)).background) b' R' A

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
