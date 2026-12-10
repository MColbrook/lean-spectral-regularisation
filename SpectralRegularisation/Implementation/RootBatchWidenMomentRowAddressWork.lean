module

public import SpectralRegularisation.Implementation.RootBatchLeaseExactHeadPairWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.MomentEmbed
open DeterministicSpectralRegularisation NLANaturalIndexCode
inductive RowKind | coeff | top | tail deriving DecidableEq
def inputOffset (mode:RowKind) (m i j:ℕ):ℕ:=match mode with
 | .coeff => i*m
 | .top => 0
 | .tail => (i*m+j)*m
def outputOffset (mode:RowKind) (m i j:ℕ):ℕ:=match mode with
 | .coeff => i*(m+1)
 | .top => i*(m+1)*(m+1)
 | .tail => (i*(m+1)+(j+1))*(m+1)
def originalPort:RowKind→ℕ | .coeff=>187510 | _=>187511
def expandedPort:RowKind→ℕ | .coeff=>187513 | _=>187514
def copyCount (mode:RowKind) (m:ℕ):ℕ:=if mode=.top then 0 else m
def rowRoute (mode:RowKind):List Assignment:=
  [.literal 4 0,.literal 5 1,.literal 6 2,.add 7 187500 5,.mul 8 187516 187500,.mul 9 187516 7,
   .add 10 187517 5,.add 187506 187512 187516]++
  (match mode with
    | .coeff=>[.add 11 8 4,.add 12 9 4,.add 187503 187500 4]
    | .top=>[.literal 11 0,.mul 12 9 7,.literal 187503 0]
    | .tail=>[.add 11 8 187517,.mul 11 11 187500,.add 12 9 10,.mul 12 12 7,.add 187503 187500 4])++
  [.mul 11 6 11,.mul 12 6 12,.add 187501 (originalPort mode) 11,.add 187502 (expandedPort mode) 12]
theorem route_widened_row (mode:RowKind) (a:MachineState) (pc:a.pc=0):
    let m:=a.indices 187500
    let i:=a.indices 187516
    let j:=a.indices 187517
    ∃ t b,execute (program (rowRoute mode)) t a=some b ∧ Halted (program (rowRoute mode)) b ∧ t≤17 ∧
      b.memory=a.memory ∧ b.registers=a.registers ∧
      b.indices 187501=a.indices (originalPort mode)+2*inputOffset mode m i j ∧
      b.indices 187502=a.indices (expandedPort mode)+2*outputOffset mode m i j ∧
      b.indices 187503=copyCount mode m ∧ b.indices 187506=a.indices 187512+i ∧
      ∀ k,12<k → k∉[187501,187502,187503,187506] → b.indices k=a.indices k:=by
  intro m i j
  let b:=run (rowRoute mode) a
  obtain ⟨ex,hh,_⟩:=program_correct (rowRoute mode) a pc
  refine ⟨_,b,ex,hh,by cases mode <;> decide,run_memory _ _,run_reals _ _,?_,?_,?_,?_,?_⟩
  · cases mode <;> simp [b,m,i,j,rowRoute,originalPort,expandedPort,inputOffset,outputOffset,run,applyAssignment,value,destination]
  · cases mode <;> simp [b,m,i,j,rowRoute,originalPort,expandedPort,inputOffset,outputOffset,run,applyAssignment,value,destination]
  · cases mode <;> simp [b,m,i,j,rowRoute,originalPort,expandedPort,copyCount,run,applyAssignment,value,destination]
  · cases mode <;> simp [b,i,rowRoute,originalPort,expandedPort,run,applyAssignment,value,destination]
  · intro k hi skip;apply run_index_outside;intro x hx eq
    have no:k∉(rowRoute mode).map destination:=by cases mode <;> simp [rowRoute,destination] at skip ⊢ <;> omega
    exact no (List.mem_map.mpr ⟨x,hx,eq.symm⟩)
end NLARootBatch.MomentEmbed
end
