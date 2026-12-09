-- evolve: parents =
-- evolve: strategy = deliberate unequal-shell obstruction
def candidate : List FlowMode := [⟨1, 0, 1⟩, ⟨0, 2, 1⟩]
theorem feasible : modeListOK candidate = true := by rfl
theorem defect_value : coeffDefect candidate = 12 := by rfl
theorem score_value : modeScore candidate = 15 := by rfl
