module

public import SpectralRegularisation.Implementation.RootBatchWidenMomentRowAddressWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentEmbed
open DeterministicSpectralRegularisation NLANaturalIndexCode
def planeOffset (side:Bool):ℕ:=if side then 2 else 0
def headPort (side:Bool):ℕ:=if side then 187481 else 187480
def sideArgs (side:Bool):List Assignment:=[
 .literal 4 0,.literal 5 1,.literal 6 2,.add 187510 (187530+planeOffset side) 4,.add 187511 (187531+planeOffset side) 4,.add 187512 (headPort side) 4,
 .add 187513 31 4,.add 7 187500 5,.mul 8 187515 7,.mul 8 8 6,.add 187514 31 8,.mul 9 8 7,.add 187519 187514 9,
 .add (187536+planeOffset side) 187513 4,.add (187537+planeOffset side) 187514 4,.literal 187516 0,.literal 187518 1]
def expandedGBase (B n m:ℕ):ℕ:=B+2*(n*(m+1))
def expandedEnd (B n m:ℕ):ℕ:=expandedGBase B n m+2*(n*((m+1)*(m+1)))
structure ExpansionLayout (side:Bool)(n m:ℕ)(a b:MachineState):Prop where
  coeff:b.indices 187510=a.indices (187530+planeOffset side)
  gram:b.indices 187511=a.indices (187531+planeOffset side)
  head:b.indices 187512=a.indices (headPort side)
  outC:b.indices 187513=a.indices 31
  outG:b.indices 187514=expandedGBase (a.indices 31) n m
  endAt:b.indices 187519=expandedEnd (a.indices 31) n m
  savedC:b.indices (187536+planeOffset side)=a.indices 31
  savedG:b.indices (187537+planeOffset side)=expandedGBase (a.indices 31) n m
  zero:b.indices 187516=0
  one:b.indices 187518=1
theorem allocate_widened_side (side:Bool)(n m:ℕ)(a:MachineState)(pc:a.pc=0)(dn:a.indices 187515=n)(dm:a.indices 187500=m):
    let b:=run (sideArgs side) a
    execute (program (sideArgs side)) 17 a=some b ∧ Halted (program (sideArgs side)) b ∧ ExpansionLayout side n m a b ∧
      b.memory=a.memory ∧ b.registers=a.registers ∧ ∀ k,k∉(sideArgs side).map destination → b.indices k=a.indices k:=by
  intro b;obtain ⟨ex,hh,_⟩:=program_correct (sideArgs side) a pc
  refine ⟨ex,hh,?_,run_memory _ _,run_reals _ _,?_⟩
  · cases side <;> constructor <;> simp [b,sideArgs,headPort,planeOffset,expandedGBase,expandedEnd,run,applyAssignment,destination,value,dn,dm] <;> ring
  · intro k hk;apply run_index_outside _ _ _;intro w hw eq;exact hk (List.mem_map.mpr ⟨_,hw,eq.symm⟩)
end NLARootBatch.MomentEmbed
end
