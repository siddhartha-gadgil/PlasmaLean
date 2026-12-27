/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapResponse
public import PlasmaLean.Design.CircularMovingGraphRelCapTraceCases

/-! # Field convergence at arbitrary moving origins in a dilated winding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox Channel)
open GraphMetric GraphMetric.LaunchCap CoilControl

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction

variable {S L C : ℝ} {a : ℕ → Space} {s : Sensors} {P' : Parameters}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {g : Fin 6 → Spacetime → Space → ℝ}

open PlanarCap

variable {K₀ : Set Space} {l : ℝ} {j : Jet K₀ 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a₀ : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {C₀ : ℝ} {x : Rel.Kernel.Zone a₀ c 1}
    {y : Rel.Kernel.Zone a₀ c 0.9} {e : ℝ}

variable {M : ℝ} {T ρ N P R δ : ℕ → ℝ}
    {G : ℕ → ℝ → Cell → Cell} {src : ∀ n, Source (charges e) (T n) (ρ n) M (N n) (P n) (G n)}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {k : ℕ → MaxwellGroup.Kernel} {p : ∀ n, 0 ≤ T n} {D : ℕ → Flight.Field}
    {x₀ : ℕ → Total} {u₀ : ℕ → MaxwellGroup.State}
    {u : ∀ n, History (T n)} {f : ℕ → ℝ → Total}

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {Λ ε : ℕ → ℝ} {d P₀ R₀ : ℝ}

/-- At any sequence of moving origins we can keep all six tested limits and the
controlled local source while identifying the electromagnetic limit by the launch
and current on each backward enlargement. -/
theorem Sample.dilated (w : Sample T f S L C a s P' F z g)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (b : LaunchCap.Bounds v H C₀) (growth : Tendsto Λ atTop atTop) (pos : ∀ n, 0 < Λ n)
    (init : ∀ n, Initialized v H x y e d M P₀ R₀ (Λ n) (x₀ n) (u₀ n))
    (unit : ∀ n, (k n).UnitAt (ε n)) (thin : Tendsto ε atTop (𝓝 0))
    (r : ∀ n, Pulse (src n) h masses masses_pos (k n) (p n) (D n) (δ n) (R n)
      (x₀ n) (u₀ n) (u n) (f n))
    (cf : ∀ n, M+T n*N n ≤ C)
    (fast : Continuous s.w.χ) (outer : Continuous s.v.χ) :
    ∃ (φ : ℕ → ℕ) (I J : Set Space) (Q : Space → Fiber), StrictMono φ ∧
      let l := z ∘ φ
      Sample T f S L C a s P' F l g ∧
      ((∃ q w, Tendsto (reference (Λ ∘ l) (a ∘ l)) atTop (𝓝 q) ∧
        Pattern i o Ψ q w I J ∧ Q = launchProfile v H q I J) ∨
       (Tendsto (fun n => ‖reference Λ a (l n)‖) atTop atTop ∧
        I = ∅ ∧ J = ∅ ∧ Q = 0)) ∧
      (∀ b R, Tendsto (fun n => ∫ t in ball b R ×ˢ univ,
        ‖x₀ (l n) (PlanarCap.shifted (a (l n)) t) - particles x y d I J t‖^2 ∂ν) atTop (𝓝 0)) ∧
      ∀ t ∈ Ico 0 S, ∀ b R,
        ∃ V : MaxwellGroup.State, (∀ᵐ y, y ∈ ball b (R+1+t) → V y = Q y) ∧
          Tendsto (fun n => localization b (R+1+t)
            (MaxwellGroup.Kernel.moved (-a (l n)) (u₀ (l n)))) atTop
            (𝓝 (localization b (R+1+t) V)) ∧
          Response p k u a l b R t V (sourceMoment masses (charges e) L g) := by
  obtain ⟨φ,I,J,Q,l,pattern,launch⟩ := launch_limits (L := Λ ∘ z)
    (f := x₀ ∘ z) (S := u₀ ∘ z) wall b (growth.comp w.mono.tendsto_atTop)
    (fun n => pos (z n)) (a ∘ z) (fun n => init (z n))
  have sample := w.subseq fast outer l
  refine ⟨φ,I,J,Q,l,sample,pattern,fun b R => (launch b R).2,?_⟩
  intro t ht b R
  obtain ⟨V,j,i⟩ := (launch b (R+1+t)).1
  exact ⟨V,j,i,sample.response (M := fun _ => M) (b₀ := b) (r := R) (V := V)
    r ht unit thin cf i⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
