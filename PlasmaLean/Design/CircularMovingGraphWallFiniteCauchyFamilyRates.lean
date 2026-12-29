/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyFamilyFields

/-! # Recovering the evolution equation along varying launches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

open Limit

variable {Ω ι : Type} [Fintype ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}
variable {R T C t s : ℝ} {x y : Space} {f : Profile ι} {w : Word}

namespace Batch

variable {F : Ω → Profile ι} (G : ∀ o, Limit.Family A (F o) T C) (p : Ultrafilter Ω)

def rate (i : ι) (t : ℝ) (x : Space) :=
  flux A i (data G p t x)

def mixed (i : ι) (b : Fin 3) (t : ℝ) (x : Space) :=
  Limit.variation A i (data G p t x) (dir G p b t x)

theorem rate_cts (a : Localized A) (i : ι) (ht : |t| < T) (x : Space) :
    ContinuousAt (Function.uncurry (rate G p i)) (t,x) :=
  (smooth_flux a i).continuous.continuousAt.comp (data_cts G p ht x)

theorem mixed_cts (a : Localized A) (i : ι) (b : Fin 3) (ht : |t| < T) (x : Space) :
    ContinuousAt (Function.uncurry (mixed G p i b)) (t,x) := by
  have z := (continuous_variation a i).continuousAt.comp ((data_cts G p ht x).prodMk (dir_cts G p b ht x))
  unfold Function.uncurry mixed
  simpa only [Function.comp_def,Function.uncurry] using z

private theorem pass_time {D : Ω → ℝ → ℝ} {L : ℝ → Space → ℝ}
    (i : ι) (hw : w.length ≤ 4) (ht : |t| < T)
    (c : ContinuousAt (Function.uncurry L) (t,x))
    (d : Tendsto (Function.uncurry D) (p.toFilter ×ˢ 𝓝 t) (𝓝 (L t x)))
    (h : ∀ o s, |s| < T →
      HasDerivAt (fun r => (G o).value i w r x) (D o s) s) :
    HasDerivAt (fun s => value G p i w s x) (L t x) t := by
  have m : ∀ᶠ s in 𝓝 t, |s| < T := continuous_abs.continuousAt.eventually (gt_mem_nhds ht)
  refine hasDerivAt_of_tendstoUniformlyOnFilter (l := p.toFilter)
    (g := fun s => value G p i w s x) (g' := fun s => L s x)
    (f := fun o s => (G o).value i w s x) (f' := D)
    (uniform_of_joint p ?_ d) (tendsto_snd.eventually m |>.mono fun z hz => h z.1 z.2 hz)
    (m.mono fun _ hs => point G p i hw hs x)
  exact c.comp (f := fun s => (s,x)) (continuousAt_id.prodMk continuousAt_const)

theorem time (a : Localized A) (i : ι) (ht : |t| < T) (x : Space) :
    HasDerivAt (fun s => value G p i [] s x) (rate G p i t x) t := by
  refine pass_time G p (D := fun o s => (G o).rate i s x)
    i (by simp) ht (rate_cts G p a i ht x) ?_ (fun o _ hs => (G o).time a i hs x)
  exact ((smooth_flux a i).continuous.tendsto _).comp (data_limit G p ht x)

theorem time_spatial (a : Localized A) (i : ι) (b : Fin 3) (ht : |t| < T) (x : Space) :
    HasDerivAt (fun s => value G p i [b] s x) (mixed G p i b t x) t := by
  refine pass_time G p (D := fun o s => (G o).mixed i b s x)
    i (by simp) ht (mixed_cts G p a i b ht x) ?_
    (fun o _ hs => (G o).time_spatial a i b hs x)
  have z := ((continuous_variation a i).tendsto _).comp
    ((data_limit G p ht x).prodMk_nhds (dir_limit G p b ht x))
  unfold Function.uncurry Limit.Family.mixed mixed
  simpa only [Function.uncurry,Function.comp_def] using z

end Batch

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
