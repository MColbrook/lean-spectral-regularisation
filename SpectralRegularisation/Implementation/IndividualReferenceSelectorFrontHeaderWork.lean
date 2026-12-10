module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorDefinitionsWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Fixed raw-input setup for all point scans. Every pointer, loop constant,
threshold and ratio factor is computed by charged ordinary instructions. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorFrontHeader
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANaturalIndexSSA

def headerAssignments : List Assignment := [
  .literal 114109 0,.literal 114161 1,.literal 114162 2,
  .add 114100 0 114109,.add 114101 114001 114109,
  .add 114102 114002 114109,.add 114103 114003 114109,
  .add 114104 31 114109,.mul 114163 114100 114162,
  .add 114105 114104 114163,.add 114108 114105 114163,
  .add 114107 31 114109,.literal 114106 0,.literal 114013 0,
  .add 114010 114104 114109,.add 114011 114105 114109,.add 114012 114108 114109]

def headerState (s : MachineState) : MachineState := run headerAssignments {s with pc:=0}

structure Header (initial s : MachineState) : Prop where
  zero : s.indices 114109=0
  one : s.indices 114161=1
  two : s.indices 114162=2
  count : s.indices 114100=initial.indices 0
  nodes : s.indices 114101=initial.indices 114001
  alpha : s.indices 114102=initial.indices 114002
  beta : s.indices 114103=initial.indices 114003
  gap : s.indices 114104=initial.indices 31
  score : s.indices 114105=initial.indices 31+2*initial.indices 0
  source_frontier : s.indices 114107=initial.indices 31
  output_end : s.indices 114108=initial.indices 31+4*initial.indices 0
  counter : s.indices 114106=0
  bad_count : s.indices 114013=0
  gap_public : s.indices 114010=initial.indices 31
  score_public : s.indices 114011=initial.indices 31+2*initial.indices 0
  weights_public : s.indices 114012=initial.indices 31+4*initial.indices 0

theorem header_length : headerAssignments.length=17 := by decide

theorem header_safe : Safe headerAssignments := by decide +kernel

theorem header_write_regions : headerAssignments.all (fun a=>decide
    ((114100 ≤ destination a ∧ destination a<114200) ∨
      (114010 ≤ destination a ∧ destination a<114014)))=true := by decide +kernel

theorem header_index_frame (s : MachineState) (i : ℕ)
    (hPrivate : i<114100 ∨ 114200 ≤ i) (hOutput : i<114010 ∨ 114014 ≤ i) :
    (headerState s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha he
  have hw:=of_decide_eq_true ((List.all_eq_true.mp header_write_regions) a ha)
  omega

theorem header_equations (s : MachineState) : ∀ a∈headerAssignments,
    (headerState s).indices (destination a)=value a (headerState s).indices :=
  run_equations headerAssignments header_safe {s with pc:=0}

theorem header_constants (s : MachineState) : (headerState s).indices 114109=0 ∧
    (headerState s).indices 114161=1 ∧ (headerState s).indices 114162=2 := by
  have E:=header_equations s
  exact ⟨E (.literal 114109 0) (by simp [headerAssignments]),
    E (.literal 114161 1) (by simp [headerAssignments]),
    E (.literal 114162 2) (by simp [headerAssignments])⟩

theorem header_copy (s : MachineState) (d source : ℕ)
    (hm : Assignment.add d source 114109∈headerAssignments)
    (hs : source<114100 ∨ 114200 ≤ source) (ho : source<114010 ∨ 114014 ≤ source) :
    (headerState s).indices d=s.indices source := by
  have h:=header_equations s (.add d source 114109) hm
  change (headerState s).indices d=(headerState s).indices source+(headerState s).indices 114109 at h
  rw [(header_constants s).1,Nat.add_zero,header_index_frame s source hs ho] at h
  exact h

theorem header_result (s : MachineState) : Header s (headerState s) := by
  let f:=(headerState s).indices
  have E (a : Assignment) (ha : a∈headerAssignments) : f (destination a)=value a f :=header_equations s a ha
  have hz : f 114109=0 := (header_constants s).1
  have ho : f 114161=1 := (header_constants s).2.1
  have ht : f 114162=2 := (header_constants s).2.2
  have hn : f 114100=s.indices 0 := header_copy s _ _ (by simp [headerAssignments]) (Or.inl (by decide)) (Or.inl (by decide))
  have hNode : f 114101=s.indices 114001 := header_copy s _ _ (by simp [headerAssignments]) (Or.inl (by decide)) (Or.inl (by decide))
  have ha : f 114102=s.indices 114002 := header_copy s _ _ (by simp [headerAssignments]) (Or.inl (by decide)) (Or.inl (by decide))
  have hb : f 114103=s.indices 114003 := header_copy s _ _ (by simp [headerAssignments]) (Or.inl (by decide)) (Or.inl (by decide))
  have hG : f 114104=s.indices 31 := header_copy s _ _ (by simp [headerAssignments]) (Or.inl (by decide)) (Or.inl (by decide))
  have hF : f 114107=s.indices 31 := header_copy s _ _ (by simp [headerAssignments]) (Or.inl (by decide)) (Or.inl (by decide))
  have hWidth : f 114163=2*s.indices 0 := by
    have h:=E (.mul 114163 114100 114162) (by simp [headerAssignments])
    simpa only [destination,value,hn,ht,Nat.mul_comm] using h
  have hS : f 114105=s.indices 31+2*s.indices 0 := by
    simpa only [destination,value,hG,hWidth] using E (.add 114105 114104 114163) (by simp [headerAssignments])
  have hEnd : f 114108=s.indices 31+4*s.indices 0 := by
    have h:=E (.add 114108 114105 114163) (by simp [headerAssignments])
    simp only [destination,value,hS,hWidth] at h
    omega
  refine ⟨hz,ho,ht,hn,hNode,ha,hb,hG,hS,hF,hEnd,?_,?_,?_,?_,?_⟩
  · exact E (.literal 114106 0) (by simp [headerAssignments])
  · exact E (.literal 114013 0) (by simp [headerAssignments])
  · simpa only [destination,value,hG,hz,Nat.add_zero] using E (.add 114010 114104 114109) (by simp [headerAssignments])
  · simpa only [destination,value,hS,hz,Nat.add_zero] using E (.add 114011 114105 114109) (by simp [headerAssignments])
  · simpa only [destination,value,hEnd,hz,Nat.add_zero] using E (.add 114012 114108 114109) (by simp [headerAssignments])

def scalarProgram : Program := [
  .literal 14 1 1,.mul 15 114001 114001 2,.mul 16 114000 114000 3,
  .indexToReal 19 114100 4,.mul 20 19 19 5,.literal 21 4294967296 6,
  .mul 21 21 20 7,.div 16 16 21 8,.literal 17 256 9,.halt]

def scalarPrepared (s : MachineState) : MachineState :=
  {s with
    pc:=7
    registers:=Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.registers 14 1) 15 ((s.registers 114001)^2))
      16 ((s.registers 114000)^2)) 19 (s.indices 114100:ℝ))
      20 ((s.indices 114100:ℝ)^2)) 21 ((2:ℝ)^32*(s.indices 114100:ℝ)^2)}

def scalarFinished (s : MachineState) : MachineState :=
  {scalarPrepared s with
    pc:=9
    registers:=Function.update (Function.update (scalarPrepared s).registers
      16 ((s.registers 114000)^2/((2:ℝ)^32*(s.indices 114100:ℝ)^2))) 17 256}

theorem scalar_prepare_execute (s : MachineState) (hp : s.pc=0) :
    execute scalarProgram 7 s=some (scalarPrepared s) := by
  norm_num [execute,step,scalarProgram,hp,scalarPrepared,pow_two]

theorem scalar_finish_execute (s : MachineState) (hn : 1 ≤ s.indices 114100) :
    execute scalarProgram 2 (scalarPrepared s)=some (scalarFinished s) := by
  have hN : (0:ℝ)<(s.indices 114100:ℝ) := by exact_mod_cast (show 0<s.indices 114100 by omega)
  have hD : ((2:ℝ)^32*(s.indices 114100:ℝ)^2)≠0 := ne_of_gt (by positivity)
  simp [execute,step,scalarProgram,scalarPrepared,scalarFinished,hD]

theorem scalar_correct (s : MachineState) (hp : s.pc=0) (hn : 1 ≤ s.indices 114100) :
    execute scalarProgram 9 s=some (scalarFinished s) ∧ Halted scalarProgram (scalarFinished s) := by
  constructor
  · rw [show (9:ℕ)=7+2 by decide,execute_add,scalar_prepare_execute s hp,Option.bind_some]
    exact scalar_finish_execute s hn
  · simp [Halted,scalarProgram,scalarFinished]

theorem scalar_values (s : MachineState) :
    (scalarFinished s).registers 14=1 ∧ (scalarFinished s).registers 15=(s.registers 114001)^2 ∧
    (scalarFinished s).registers 16=(s.registers 114000)^2/((2:ℝ)^32*(s.indices 114100:ℝ)^2) ∧
    (scalarFinished s).registers 17=256 := by simp [scalarFinished,scalarPrepared]

theorem scalar_indices (s : MachineState) : (scalarFinished s).indices=s.indices := rfl
theorem scalar_memory (s : MachineState) : (scalarFinished s).memory=s.memory := rfl

theorem scalar_reals (s : MachineState) (i : ℕ) (hi : 24 ≤ i) :
    (scalarFinished s).registers i=s.registers i := by
  have h14 : i≠14 := by omega
  have h15 : i≠15 := by omega
  have h16 : i≠16 := by omega
  have h17 : i≠17 := by omega
  have h19 : i≠19 := by omega
  have h20 : i≠20 := by omega
  have h21 : i≠21 := by omega
  simp [scalarFinished,scalarPrepared,h14,h15,h16,h17,h19,h20,h21]

end NLAIndividualReferenceSelectorFrontHeader
end
