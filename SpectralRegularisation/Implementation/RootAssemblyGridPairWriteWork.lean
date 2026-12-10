module


public import SpectralRegularisation.Implementation.RootAssemblyGridRecordWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridBuild
open DeterministicSpectralRegularisation

def pairProgram : Program :=
  [.read 1 60 1,.read 2 61 2,.read 3 62 3,.read 4 63 4,.read 5 64 5,
   .add 3 3 3 6,.add 4 4 4 7,.sub 1 1 3 8,.sub 2 2 4 9,
   .div 1 1 40 10,.div 2 2 40 11,.sub 3 1 5 12,.add 4 1 5 13,
   .write 65 3 14,.write 66 4 15,.sub 3 2 5 16,.add 4 2 5 17,
   .write 67 3 18,.write 68 4 19,.literal 3 5 20,.mul 3 3 5 21,
   .write 69 3 22,.halt]

def raw (s : MachineState) (k : ℕ) := s.memory (s.indices k)
def cx (s : MachineState) := (raw s 60-(raw s 62+raw s 62))/s.registers 40
def cy (s : MachineState) := (raw s 61-(raw s 63+raw s 63))/s.registers 40
def radius (s : MachineState) := raw s 64

def writes (m : ℕ→ℝ) (addr : ℕ→ℕ) (x y r : ℝ) : ℕ→ℝ :=
  Function.update (Function.update (Function.update (Function.update
    (Function.update m (addr 65) (x-r)) (addr 66) (x+r)) (addr 67) (y-r))
    (addr 68) (y+r)) (addr 69) (5*r)

def pairAfter (s : MachineState) : MachineState where
  pc:=22
  indices:=s.indices
  memory:=writes s.memory s.indices (cx s) (cy s) (radius s)
  registers:=Function.update (Function.update (Function.update (Function.update
    (Function.update s.registers 5 (radius s)) 1 (cx s)) 2 (cy s))
    4 (cy s+radius s)) 3 (5*radius s)

theorem pair_run (s : MachineState) (nonzero : s.registers 40≠0) :
    execute pairProgram 22 {s with pc:=0}=some (pairAfter s) ∧ Halted pairProgram (pairAfter s) := by
  let w0:={s with pc:=0}
  let w1:={w0 with pc:=1,registers:=Function.update w0.registers 1 (raw s 60)}
  let w2:={w1 with pc:=2,registers:=Function.update w1.registers 2 (raw s 61)}
  let w3:={w2 with pc:=3,registers:=Function.update w2.registers 3 (raw s 62)}
  let w4:={w3 with pc:=4,registers:=Function.update w3.registers 4 (raw s 63)}
  let w5:={w4 with pc:=5,registers:=Function.update w4.registers 5 (radius s)}
  let w6:={w5 with pc:=6,registers:=Function.update w5.registers 3 (raw s 62+raw s 62)}
  let w7:={w6 with pc:=7,registers:=Function.update w6.registers 4 (raw s 63+raw s 63)}
  let w8:={w7 with pc:=8,registers:=Function.update w7.registers 1 (raw s 60-(raw s 62+raw s 62))}
  let w9:={w8 with pc:=9,registers:=Function.update w8.registers 2 (raw s 61-(raw s 63+raw s 63))}
  let w10:={w9 with pc:=10,registers:=Function.update w9.registers 1 (cx s)}
  let w11:={w10 with pc:=11,registers:=Function.update w10.registers 2 (cy s)}
  let w12:={w11 with pc:=12,registers:=Function.update w11.registers 3 (cx s-radius s)}
  let w13:={w12 with pc:=13,registers:=Function.update w12.registers 4 (cx s+radius s)}
  let w14:={w13 with pc:=14,memory:=Function.update w13.memory (s.indices 65) (cx s-radius s)}
  let w15:={w14 with pc:=15,memory:=Function.update w14.memory (s.indices 66) (cx s+radius s)}
  let w16:={w15 with pc:=16,registers:=Function.update w15.registers 3 (cy s-radius s)}
  let w17:={w16 with pc:=17,registers:=Function.update w16.registers 4 (cy s+radius s)}
  let w18:={w17 with pc:=18,memory:=Function.update w17.memory (s.indices 67) (cy s-radius s)}
  let w19:={w18 with pc:=19,memory:=Function.update w18.memory (s.indices 68) (cy s+radius s)}
  let w20:={w19 with pc:=20,registers:=Function.update w19.registers 3 (((5:ℚ):ℝ))}
  let w21:={w20 with pc:=21,registers:=Function.update w20.registers 3 (((5:ℚ):ℝ)*radius s)}
  let w22:={w21 with pc:=22,memory:=Function.update w21.memory (s.indices 69) (((5:ℚ):ℝ)*radius s)}
  have first : execute pairProgram 9 w0=some w9 := by rfl
  have divX : execute pairProgram 1 w9=some w10 := by
    change ((if s.registers 40=0 then none else some w10).bind (execute pairProgram 0))=_
    rw [if_neg nonzero];rfl
  have divY : execute pairProgram 1 w10=some w11 := by
    change ((if s.registers 40=0 then none else some w11).bind (execute pairProgram 0))=_
    rw [if_neg nonzero];rfl
  have finish : execute pairProgram 11 w11=some w22 := by rfl
  have norm : w22=pairAfter s := by
    simp only [w22,w21,w20,w19,w18,w17,w16,w15,w14,w13,w12,w11,w10,w9,w8,w7,w6,w5,w4,w3,w2,w1,w0,pairAfter,writes,MachineState.mk.injEq,true_and,and_true,Rat.cast_ofNat]
    funext j
    simp [Function.update_apply]
    split_ifs <;> simp_all
  constructor
  · change execute pairProgram (9+1+1+11) w0=_
    rw [execute_add,execute_add,execute_add,first,Option.bind_some,divX,Option.bind_some,divY,Option.bind_some,finish,norm]
  · rfl


theorem pair_frame (s : MachineState) (j : ℕ) (hj : 6≤j) : (pairAfter s).registers j=s.registers j := by
  simp [pairAfter,Function.update_apply,show j≠1 by omega,show j≠2 by omega,show j≠3 by omega,
    show j≠4 by omega,show j≠5 by omega]

theorem wrote_words (m : ℕ→ℝ) (addr : ℕ→ℕ) (base : ℕ) (x y r : ℝ)
    (a : ∀ j,j<5 → addr (65+j)=base+j) :
    let m':=writes m addr x y r
    m' base=x-r ∧ m' (base+1)=x+r ∧ m' (base+2)=y-r ∧ m' (base+3)=y+r ∧ m' (base+4)=5*r ∧
      ∀ j,j<base ∨ base+5≤j → m' j=m j := by
  intro m'
  have a0:=a 0 (by decide)
  have a1:=a 1 (by decide)
  have a2:=a 2 (by decide)
  have a3:=a 3 (by decide)
  have a4:=a 4 (by decide)
  dsimp at a0 a1 a2 a3 a4
  simp [m',writes,a0,a1,a2,a3,a4,Function.update_apply]
  intro j hj
  split_ifs <;> first | rfl | omega

end NLARootAssemblyGridBuild
end
