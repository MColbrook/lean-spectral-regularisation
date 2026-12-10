module

public import SpectralRegularisation.Implementation.BalancedRecoveryDepthProgramWork

@[expose] public section

/-! Derived metadata between the three actual ceil-log calls. Source and
arena pointers are ordinary preserved inputs. Intermediate precision/log
values are obtained from their executed writes, not supplied final tables. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryDepthData
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryDepthProgram

structure Cache (m b source B : ℕ) (s : MachineState) : Prop where
  dimension : s.indices 32000=m
  bits : s.indices 32010=b
  source : s.indices 32002=source
  arena : s.indices 32003=B
  zero : s.indices 32013=0
  one : s.indices 32014=1
  two : s.indices 32015=2
  forty : s.indices 32016=40
  blocksize : s.indices 32017=8388608

theorem Cache.transfer {m b source B : ℕ} {s t : MachineState} (h : Cache m b source B s)
    (hFrame : ∀ r,2560≤r → r≠32001 → r≠32011 → r≠32012 → r≠32018 → r≠32019 →
      t.indices r=s.indices r) : Cache m b source B t := by
  rcases h with ⟨hm,hb,hs,hB,hz,ho,ht,hf,hl⟩
  constructor <;> rw [hFrame _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] <;> assumption

theorem prepared_cache {m b source B j : ℕ} {s : MachineState}
    (h : Cache m b source B s) (args : List Assignment)
    (hDest : ∀ a∈args,destination a∈[105,32001,32011,32012,32018,32019]) :
    Cache m b source B (prepared j args s) := by
  apply h.transfer
  intro r hr hn1 hn11 hn12 hn18 hn19
  change (run args {s with pc:=0}).indices r=s.indices r
  apply run_index_outside
  intro a ha
  have hd:=hDest a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with hd|hd|hd|hd|hd|hd <;> rw [hd] <;> omega

theorem first_values (m b source B : ℕ) (s : MachineState)
    (hM : s.indices 32000=m) (hBits : s.indices 32010=b)
    (hSource : s.indices 32002=source) (hB : s.indices 32003=B) :
    let t:=prepared 0 firstAssignments s
    Cache m b source B t ∧ t.indices 105=m+1 := by
  constructor
  · constructor <;> simp [prepared,returned,firstAssignments,run,applyAssignment,destination,value,
      hM,hBits,hSource,hB]
  · simp [prepared,returned,firstAssignments,run,applyAssignment,destination,value,hM]

theorem second_values {m b source B : ℕ} (s : MachineState) (h : Cache m b source B s)
    (hLog : s.indices 100=Nat.clog 2 (m+1)) :
    let t:=prepared 2 secondAssignments s
    Cache m b source B t ∧
      t.indices 32019=b+40*m+40+Nat.clog 2 (m+1) ∧ t.indices 105=2*m := by
  refine ⟨prepared_cache h secondAssignments ?_,?_,?_⟩
  · intro a ha
    simp [secondAssignments] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [destination]
  · simp [prepared,returned,secondAssignments,run,applyAssignment,destination,value,
      h.dimension,h.bits,h.zero,h.forty,hLog,Nat.mul_comm,Nat.add_assoc]
  · simp [prepared,returned,secondAssignments,run,applyAssignment,destination,value,
      h.dimension,h.two,Nat.mul_comm]

theorem third_values {m b source B : ℕ} (s : MachineState) (h : Cache m b source B s)
    (hBits : s.indices 32019=b+40*m+40+Nat.clog 2 (m+1))
    (hLog : s.indices 100=Nat.clog 2 (2*m)) :
    let t:=prepared 4 thirdAssignments s
    Cache m b source B t ∧
      t.indices 105=m+8388608*m*(b+40*m+40+Nat.clog 2 (m+1)+Nat.clog 2 (2*m)+1) := by
  refine ⟨prepared_cache h thirdAssignments ?_,?_⟩
  · intro a ha
    simp [thirdAssignments] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [destination]
  · simp [prepared,returned,thirdAssignments,run,applyAssignment,destination,value,
      h.dimension,h.zero,h.one,h.blocksize,hBits,hLog,Nat.add_assoc]

theorem final_values {m b source B Q : ℕ} (s : MachineState) (h : Cache m b source B s)
    (hLog : s.indices 100=Nat.clog 2 Q) (hPower : s.indices 103=2^(s.indices 100)) :
    let t:=prepared 6 finalAssignments s
    Cache m b source B t ∧ t.indices 32001=Nat.clog 2 Q ∧ t.indices 32012=2^(Nat.clog 2 Q) := by
  refine ⟨prepared_cache h finalAssignments ?_,?_,?_⟩
  · intro a ha
    simp [finalAssignments] at ha
    rcases ha with rfl|rfl <;> simp [destination]
  · simp [prepared,returned,finalAssignments,run,applyAssignment,destination,value,h.zero,hLog]
  · simp [prepared,returned,finalAssignments,run,applyAssignment,destination,value,h.zero,hPower,hLog]

end NLABalancedRecoveryDepthData
end
