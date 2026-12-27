/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelAngularLimitAdjoint

/-! # Singular angular generator on moving kinetic patches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Sample
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup RelJump
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open scoped NNReal ENNReal ContDiff

variable {L : ℝ} {P : Parameters} {s : Sensors} {v : ℕ → Cell} {u : Cell}

variable {φ : Weight} {r : Fin 6 → ℝ → ℝ} {δ : ℕ → ℝ} {S : ℝ}

variable {C A : ℝ} {T : ℕ → ℝ} {c : ℕ → Space} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {f : ℕ → ℝ → Total}

def angularLimit (A L : ℝ) (g : Fin 6 → Spacetime → Space → ℝ)
    (φ : Weight) (r : Fin 6 → ℝ → ℝ) :=
  ∫ x in region A φ, cellLap φ r x (cellsOf L g x)

/-- The physical jump term converges on every fixed time prefix.
The inverse-cube singularity is allowed at zero momentum. -/
theorem weak_angular (w : Sample T f S L C c s P F z g)
    (p : ∀ n, 0 ≤ T n) (ha : A ∈ Ioo 0 S)
    (a : Test φ) (d : ∀ i, ContDiff ℝ 2 (φ i))
    (h : ∀ i, Measurable (r i)) (b : Singular L r)
    (pd : ∀ n, 0 < δ n) (lim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in (0:ℝ)..A,
      moment (offsetTest (c (z n)) φ) t
        ((multi h (δ (z n))).generator 1 (δ (z n)) (f (z n) t))) atTop
        (𝓝 (angularLimit A L g φ r)) := by
  obtain ⟨m,_,j⟩ := region_bounds a A
  have sub : region A φ ⊆ slab S := fun _ hx => ⟨(j hx).1,(j hx).2.trans ha.2⟩
  have dh : Tendsto (δ ∘ z) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim.comp w.mono.tendsto_atTop,Eventually.of_forall fun n => pd _⟩
  have l := jump_strong a d h b dh (fun n => pd _) (w.regional.subset sub)
  let V := fun n t y => cellJump φ r (δ (z n)) (WithLp.toLp 2 (t,y))
    (atPoint (f (z n) t) (y + c (z n)))
  have eq := l.endpoint (b:=V) (fun n => p (z n)) m (by
    intro n y hy
    rw [aligned_zero hy]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with x hx
    rw [hx,Pi.zero_apply,zero_mul]) (by
      intro n
      filter_upwards [w.actual n] with t ht
      filter_upwards [ht] with x hx
      unfold V
      rw [hx]
      rfl)
  apply eq.congr'
  filter_upwards [w.mono.tendsto_atTop.eventually (w.reach A ha.2)] with n hn
  exact (jump_cut a h (δ (z n)) (c (z n)) (p (z n)) ha.1.le (f (z n))).trans
    (by rw [min_eq_right hn])

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Sample
