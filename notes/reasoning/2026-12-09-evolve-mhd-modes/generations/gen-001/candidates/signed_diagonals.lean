-- evolve: parents = gen-000/diagonals, gen-000/mixed_axes
-- evolve: strategy = change amplitude and include an off-shell mode
def candidate : List FlowMode := [⟨1, 1, -2⟩, ⟨1, -1, 1⟩, ⟨0, 2, 1⟩]
theorem feasible : modeListOK candidate = true := by rfl
theorem defect_value : coeffDefect candidate = 24 := by rfl
theorem score_value : modeScore candidate = 12 := by rfl
