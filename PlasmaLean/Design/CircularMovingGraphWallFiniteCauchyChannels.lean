/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyTransport
public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyChain

/-! # Every differentiated component of the discrete right hand side -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {ι : Type} [Fintype ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}

variable {Ω : Type} {u : Ω → Profile ι} {h : Ω → ℝ} {w : List (Fin 3)}

def state (u : Ω → Profile ι) (i : ι) : Ω → Space → ℝ := fun o x => u o x i

def coeff (A : Coeff ι) (u : Ω → Profile ι) (a : Fin 3) (i j : ι) : Ω → Space → ℝ :=
  fun o x => A a i j x (u o x)

def metric (ν : ι → (ι → ℝ) → ℝ) (u : Ω → Profile ι) (i : ι) : Ω → Space → ℝ :=
  fun o x => ν i (u o x)

def rate (A : Coeff ι) (h : Ω → ℝ) (u : Ω → Profile ι) (i : ι) : Ω → Space → ℝ :=
  fun o x => rhs A (h o) (u o) x i

def channel (A : Coeff ι) (h : Ω → ℝ) (u : Ω → Profile ι) (a : Fin 3) (i j : ι) :=
  coeff A u a i j * middle h a (state u j)

def RegularFamily (u : Ω → Profile ι) := ∀ i, Controlled (state u i)

theorem RegularFamily.coeff {A : Coeff ι} (c : RegularFamily u) (b : Localized A)
    (a : Fin 3) (i j : ι) : Controlled (Hyperbolic.coeff A u a i j) :=
  b.controlled (u:=u) c a i j

theorem channel_smooth (b : Localized A) (c : RegularFamily u)
    (h : Ω → ℝ) (a : Fin 3) (i j : ι) (o : Ω) :
    ContDiff ℝ ∞ (channel A h u a i j o) :=
  ((c.coeff b a i j).smooth o).mul (smooth_centered ((c j).smooth o) _ _)

theorem rate_split (b : Localized A) (c : RegularFamily u)
    (h : Ω → ℝ) (w : List (Fin 3)) (i : ι) (o : Ω) :
    D w (rate A h u i o) =
      fun x => ∑ a, ∑ j, D w (channel A h u a i j o) x := by
  have d (a) : ContDiff ℝ ∞ (fun x => ∑ j, channel A h u a i j o x) :=
    ContDiff.sum (fun j _ => channel_smooth b c h a i j o)
  have e (a) := D_sum w (S:=Finset.univ) (u:=fun j => channel A h u a i j o)
    (fun j _ => channel_smooth b c h a i j o)
  change D w (fun x => ∑ a, ∑ j, channel A h u a i j o x) = _
  rw [D_sum (u:=fun a x => ∑ j, channel A h u a i j o x) w (fun a _ => d a)]
  simp_rw [e]

theorem rate_sup (b : Localized A) (c : RegularFamily u)
    (p : ∀ o, 0 < h o) (l : w.length ≤ 4) (i : ι) :
    Sup (spatial w (rate A h u i)) := by
  unfold spatial
  simp_rw [rate_split b c]
  apply Sup.sum (F:=fun a o x => ∑ j, D w (channel A h u a i j o) x)
  intro a _
  apply Sup.sum (F:=fun j => spatial w (channel A h u a i j))
  exact fun j _ => flux_sup a p (c.coeff b a i j) (c j) l


end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
