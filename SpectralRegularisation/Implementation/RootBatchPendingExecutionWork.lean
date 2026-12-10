module

public import SpectralRegularisation.Implementation.RootBatchPendingPacketWork

@[expose] public section

/-! Append the accepted complex phase parameter, the two actual coordinate
factors and the two nominal sign vectors to the next reserved record.
The fixed machine increments the pending count and restores public ports. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def appendCode := sequenceProgram (program allocate)
  (sequenceProgram scalarCode (sequenceProgram (Copy.code fields) (program publish)))

theorem append_record (a : MachineState) (pc : a.pc=0)
    (away : SourcesAway (a.indices 130800) (recordBase (a.indices 130800) (a.indices 130801) (a.indices 130802)) a) :
    ∃ t f,execute appendCode t a=some f ∧ Halted appendCode f ∧ t≤36*a.indices 130800+75 ∧
      Packet (a.indices 130800) (recordBase (a.indices 130800) (a.indices 130801) (a.indices 130802)) a f.memory ∧
      f.indices 130802=a.indices 130802+1 ∧ f.indices 130800=a.indices 130800 ∧ f.indices 130801=a.indices 130801 ∧
      f.indices 0=a.indices 130800 ∧ f.indices 31=a.indices 31 ∧ f.indices 15=a.indices 15 ∧ f.indices 16=a.indices 16 := by
  let n:=a.indices 130800
  let T:=recordBase n (a.indices 130801) (a.indices 130802)
  let b:=run allocate a
  obtain ⟨eb,hb,lay,bm,br⟩:=alloc_correct a pc
  change Layout (a.indices 130800) (a.indices 130801) (a.indices 130802) a b at lay
  let s:=scalarState {b with pc:=0}
  obtain ⟨es,hs⟩:=scalar_write {b with pc:=0} rfl
  have sep (p : Copy.Ports) (hp : p∈fields) : Copy.disjoint b p:=by
    have ab:=field_bounds lay p hp
    have ad:=sources_away lay away p hp
    change b.indices p.dst+b.indices p.len≤b.indices p.src ∨ b.indices p.src+b.indices p.len≤b.indices p.dst
    omega
  obtain ⟨tc,c,ec,hc,ct,ix,cm⟩:=Copy.copies_exec fields b {s with pc:=0} rfl (fun _ _=>rfl) sep
  have pcop : Packet n T a c.memory:=by
    rw [cm]
    exact packet_words lay bm br away
  have ccount : tc≤36*n+48:=by
    change tc≤6*b.indices 130815+12+(6*b.indices 130815+12+(6*b.indices 130800+12+(6*b.indices 130800+12+0))) at ct
    change tc≤36*a.indices 130800+48
    rw [lay.double,lay.nword] at ct;omega
  let d:=run publish {c with pc:=0}
  obtain ⟨ed,hd,_⟩:=NLANaturalIndexCode.program_correct publish {c with pc:=0} rfl
  have dm : d.memory=c.memory:=run_memory _ _
  have v3:=execute_sequence (Copy.code fields) (program publish) {s with pc:=0} c d tc 5 ec hc ed
  have h3:=halted_sequence (Copy.code fields) (program publish) d hd
  let after3:=relocateState (Copy.code fields).length d
  have v2:=execute_sequence scalarCode (sequenceProgram (Copy.code fields) (program publish)) {b with pc:=0}
    s after3 2 (tc+1+5) es hs v3
  have h2:=halted_sequence scalarCode (sequenceProgram (Copy.code fields) (program publish)) after3 h3
  let after2:=relocateState scalarCode.length after3
  have v1:=execute_sequence (program allocate) (sequenceProgram scalarCode (sequenceProgram (Copy.code fields) (program publish)))
    a b after2 17 (2+1+(tc+1+5)) eb hb v2
  let f:=relocateState (program allocate).length after2
  have zero : c.indices 130809=0:=(ix 130809 (by decide)).trans lay.zero
  have one : c.indices 130811=1:=(ix 130811 (by decide)).trans lay.one
  have vals : d.indices 130802=a.indices 130802+1 ∧ d.indices 130800=a.indices 130800 ∧
      d.indices 130801=a.indices 130801 ∧ d.indices 0=a.indices 130800 ∧ d.indices 31=a.indices 31 ∧
      d.indices 15=a.indices 15 ∧ d.indices 16=a.indices 16:=by
    simp [d,publish,run,applyAssignment,value,destination,zero,one,ix _ (by decide : 130800≤130802),lay.index,
      ix _ (by decide : 130800≤130800),lay.nword,ix _ (by decide : 130800≤130801),lay.baseFrame,
      ix _ (by decide : 130800≤130827),lay.oldFrontier,ix _ (by decide : 130800≤130828),lay.oldLeft,
      ix _ (by decide : 130800≤130829),lay.oldRight]
  refine ⟨_,f,v1,halted_sequence _ _ _ h2,?_,?_,vals⟩
  · change 17+1+(2+1+(tc+1+5))≤36*n+75;omega
  · change Packet n T a d.memory;rwa [dm]

end NLARootBatch.Log
end
