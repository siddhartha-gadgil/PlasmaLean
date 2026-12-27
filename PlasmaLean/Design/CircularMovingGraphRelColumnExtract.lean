/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnReference
public import PlasmaLean.Design.CircularMovingGraphRelColumnStopped
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothUnit

/-! # A common stopped limit for the two-sided launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {q : Fin 6 → ℝ} {T ρ M N P R W b Z D L C : ℝ}
    {G : ℝ → Cell → Cell} {rate : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r : Seed q}
    {s : Transfer.Sensors} {par : Parameters}

/-- Simultaneous angular and spatial regularisation. The stopping times
are extracted before the velocity averages. Their common positive lower
bound leaves a nonempty interval on which every interior test is valid. -/
theorem extract_sample (m : Fin 6 → ℝ) (pm : ∀ i, 0 < m i)
    (a : Source q T ρ M N P G) (hr : ∀ i, Measurable (rate i))
    (p : 0 < T) (lp : P < L) (pl : 0 < L)
    (f₁ : Fits l M P) (f₂ : Fits r M P)
    (me : Measurable H) (bd : ∀ y, ‖H y‖ ≤ D) (tangent : ∀ z, H z 2 = 0)
    (pz : 0 ≤ Z) (span : Z+10+2*T ≤ b) (space : b+T+3+2*(b+1) ≤ R)
    (wide : (R+T+T+1)+T+2+2*(R+T+T+1) ≤ W)
    (ct : ∀ i, ContinuousOn (rate i) (Ioi 0))
    (pos : ∀ i, ∀ v > 0, 0 ≤ rate i v)
    (cf : M+T*N ≤ C) (ca : ρ*(M+T*N)+N ≤ C)
    (box : M+T*N ≤ s.v.M) (fuel : M ≤ par.A)
    (fast : Continuous s.w.χ) (outer : Continuous s.v.χ) :
    ∃ (x₀ : Total) (v : MemLp (traceField axis W H) 2 volume)
      (δ h : ℕ → ℝ) (k : ℕ → MaxwellGroup.Kernel)
      (u : ℕ → History T) (f : ℕ → ℝ → Total) (t : ℕ → ℝ) (S : ℝ), ∃ F z g,
      Start q M P R x₀ ∧ ⇑x₀ =ᵐ[Species.ν] init l r axis R Z ∧
      Slab axis T b W x₀ (RelBackground.coilState v) noField ∧
      (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ n, (k n).UnitAt (h n)) ∧ (∀ n, h n ≤ 1) ∧ Tendsto h atTop (𝓝 0) ∧
      (∀ n, Model m q pm (k n) p.le noField axis W (ρ+(δ n)⁻¹) M N P R
        (a.gain hr (δ n)) x₀ (RelBackground.coilState v) (u n) (f n)) ∧
      (∀ n, Stop q (E (k n) p.le (u n)) (R+T) P T L (t n)) ∧
      Tendsto t atTop (𝓝 S) ∧ 0 < S ∧
      Pulse.Sample t f S L C (fun _ => 0) s par F z g := by
  obtain ⟨posLife,x₀,v,j,e,sl,run⟩ := reference m pm a hr p lp f₁ f₂ me bd tangent
    (by linarith : 0 ≤ b) pz space wide
  let h (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have pd (n : ℕ) : 0 < h n := by unfold h; positivity
  have small (n : ℕ) : h n ≤ 1 := (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr
    (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have shrink : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let k n := MaxwellGroup.Kernel.regularizer (pd n)
  have unit n : (k n).UnitAt (h n) := MaxwellGroup.Kernel.regularizer_unit (pd n)
  choose u f t model stop lower _ using fun n => run (pd n) (unit n) (small n)
  have a₀ (n) : t n ∈ Icc (life q T P L (ceiling q M N D L T)) T :=
    ⟨lower n,(stop n).le⟩
  obtain ⟨S,rng,ψ,mono,lim⟩ := isCompact_Icc.tendsto_subseq a₀
  have ps := posLife.trans_le rng.1
  have lim₀ := shrink.comp mono.tendsto_atTop
  refine ⟨x₀,v,h ∘ ψ,h ∘ ψ,k ∘ ψ,u ∘ ψ,f ∘ ψ,t ∘ ψ,S,?_⟩
  obtain ⟨F,z,g,sample⟩ := stopped_sample (k:=k ∘ ψ) (u:=u ∘ ψ) (f:=f ∘ ψ)
    (δ:=h ∘ ψ) (h:=h ∘ ψ) (fun n => model (ψ n)) j (by linarith)
    (fun n => pd (ψ n)) (fun n => unit (ψ n)) (fun n => stop (ψ n)) lim
    ct pos pl ps cf ca box fuel fast outer
  exact ⟨F,z,g,j,e,sl,fun n => pd (ψ n),lim₀,fun n => unit (ψ n),
    fun n => small (ψ n),lim₀,fun n => model (ψ n),fun n => stop (ψ n),lim,ps,sample⟩

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
