/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapSample

/-! # Maxwell response of a common subsequence -/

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

variable {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {τ ρ M N P R δ : ℕ → ℝ} {G : ℕ → ℝ → Cell → Cell}
    {src : ∀ n, Source q (τ n) (ρ n) (M n) (N n) (P n) (G n)}
    {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)}
    {k : ℕ → MaxwellGroup.Kernel} {p : ∀ n, 0 ≤ τ n} {D : ℕ → Flight.Field}
    {x : ℕ → Total} {Y : ℕ → MaxwellGroup.State}
    {u : ∀ n, History (τ n)} {f : ℕ → ℝ → Total}
    {T : ℝ} {b₀ : Space} {r : ℝ} {h : ℕ → ℝ} {V : MaxwellGroup.State}

def Response (p : ∀ n, 0 ≤ τ n) (k : ℕ → MaxwellGroup.Kernel)
    (u : ∀ n, History (τ n)) (a : ℕ → Space) (z : ℕ → ℕ)
    (b₀ : Space) (r T : ℝ) (V : MaxwellGroup.State) (j : ℝ → Space → Fiber) : Prop :=
    ∃ J : ℝ → MaxwellGroup.State, IntegrableOn J (Ioc 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), ⇑(J t) =ᵐ[volume] (ball b₀ (r+1+T+1)).indicator (j t)) ∧
    ∃ W : ℕ → ℝ → MaxwellGroup.State,
      (∀ n t, ∀ᵐ y, W n t y = (k (z n)).observe (extend (p (z n)) (u (z n)) t) (a (z n)+y)) ∧
      TendstoUniformlyOn (fun n t => localization b₀ r (W n t))
        (fun t => localization b₀ r (forced V (fun s => -J s) t)) atTop (Icc 0 T)

/-- The accelerating field and the six observed densities have compatible
limits on the very same sequence. There is no current convergence hypothesis. -/
theorem Sample.response (w : Sample τ f S L C a s P' F z g)
    (b : ∀ n, Pulse (src n) hr m pm (k n) (p n) (D n) (δ n) (R n) (x n) (Y n) (u n) (f n))
    (pt : T ∈ Ico 0 S)
    (unit : ∀ n, (k n).UnitAt (h n)) (d : Tendsto h atTop (𝓝 0))
    (cf : ∀ n, M n + τ n*N n ≤ C)
    (i : Tendsto (fun n => localization b₀ (r+1+T) (MaxwellGroup.Kernel.moved (-a (z n)) (Y (z n))))
      atTop (𝓝 (localization b₀ (r+1+T) V))) :
    Response p k u a z b₀ r T V (sourceMoment m q L g) := by
  have l := w.mono.tendsto_atTop
  exact sampled_fields (τ := τ ∘ z) (src := fun n => src (z n))
    (D := D ∘ z) (δ := δ ∘ z) (R := R ∘ z) (x := x ∘ z) (Y := Y ∘ z)
    (u := fun n => u (z n)) (f := f ∘ z) (c := a ∘ z) (h := h ∘ z)
    (fun n => b (z n)) pt.1 (l.eventually (w.reach T pt.2))
    (fun n => unit (z n)) (d.comp l) (fun n => cf (z n)) (fun n => w.cap (z n))
    i (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right pt.2.le)
      le_rfl) (w.moments m q pm))

theorem Sample.subseq (w : Sample τ f S L C a s P' F z g)
    (fast : Continuous s.w.χ) (outer : Continuous s.v.χ) {φ : ℕ → ℕ}
    (l : StrictMono φ) : Sample τ f S L C a s P' F (z ∘ φ) g := by
  have t : ∀ᵐ x ∂volume.restrict (slab S), TestsAt L (centered F a (z ∘ φ)) g x :=
    w.tests.mono fun _ e i ψ h => (e i ψ h).comp l.tendsto_atTop
  have o := w.observations
  have u : Observations (volume.restrict (slab S)) P' s L C (aligned τ F a (z ∘ φ)) g :=
    ⟨fun i n => o.joint i (φ n),o.meas,fun i n => o.box i (φ n),
      fun i e n => o.fuel i e (φ n),o.coarse,fun i => (o.moments i).mono fun _ h ψ e =>
        (h ψ e).comp l.tendsto_atTop⟩
  exact ⟨w.mono.comp l,w.reach,w.cap,w.meas,w.integrable,w.represents,w.out,w.bound,t,
    throughout_of_slab t,u,u.regional fast outer⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
