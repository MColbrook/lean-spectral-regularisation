module


public import SpectralRegularisation.Implementation.RootAssemblyGridPairAddressWork
public import SpectralRegularisation.Implementation.RootAssemblyGridPairWriteWork
public import SpectralRegularisation.Implementation.RootAssemblyGridPairAdvanceWork
public import SpectralRegularisation.Implementation.RootAssemblyGridPairFillingWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridBuild
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def center (s : MachineState) (d : ℕ) :=
  (s.memory (s.indices 40+2*s.indices 49+d) -
   (s.memory (s.indices 41+2*s.indices 50+d)+s.memory (s.indices 41+2*s.indices 50+d)))/s.registers 40

def rad (s : MachineState) := s.memory (s.indices 42+s.indices 49)
def target (s : MachineState) := s.indices 43+5*s.indices 48

def buildBody := sequenceProgram (sequenceProgram (program addresses) pairProgram) advance

structure Built (s f : MachineState) : Prop where
  ctr : f.indices 48=s.indices 48+1
  col : f.indices 50<s.indices 45
  linear : f.indices 49*s.indices 45+f.indices 50=s.indices 48+1
  ix : ∀ j,j<48 ∨ 73≤j → f.indices j=s.indices j
  real : ∀ j,6≤j → f.registers j=s.registers j
  loX : f.memory (target s)=center s 0-rad s
  hiX : f.memory (target s+1)=center s 0+rad s
  loY : f.memory (target s+2)=center s 1-rad s
  hiY : f.memory (target s+3)=center s 1+rad s
  wt : f.memory (target s+4)=5*rad s
  frame : ∀ j,j<target s ∨ target s+5≤j → f.memory j=s.memory j

theorem build_body_run (s : MachineState) (nz : s.registers 40≠0)
    (col : s.indices 50<s.indices 45) (lin : s.indices 49*s.indices 45+s.indices 50=s.indices 48) :
    ∃ t f,execute buildBody t {s with pc:=0}=some f ∧ Halted buildBody f ∧ t≤46 ∧ Built s f := by
  let g:=located s
  let h:=pairAfter g
  obtain ⟨eg,hg⟩:=address_run s
  obtain ⟨u0,u1,v0,v1,ra,dest,rg,mg,ix⟩:=address_fields s
  have re : g.registers=s.registers := rg
  have me : g.memory=s.memory := mg
  have x : cx g=center s 0:=by simp [g,cx,raw,center,u0,v0,mg,rg]
  have y : cy g=center s 1:=by simp [g,cy,raw,center,u1,v1,mg,rg]
  have rd : radius g=rad s:=by simp [g,radius,rad,raw,ra,mg]
  obtain ⟨eh,halt⟩:=pair_run g (by rw [re];exact nz)
  have both:=execute_sequence (program addresses) pairProgram {s with pc:=0} g h 16 22 eg hg eh
  have hb:=halted_sequence (program addresses) pairProgram h halt
  have ih (j : ℕ) (hj : j<60 ∨ 73≤j) : h.indices j=s.indices j:=ix j hj
  obtain ⟨t,f,ex,hf,ct,c,j,linf,ifm,mem,regs⟩:=advance_run h (by rw [ih 50 (by decide),ih 45 (by decide)];exact col)
    (by rw [ih 49 (by decide),ih 45 (by decide),ih 50 (by decide),ih 48 (by decide)];exact lin)
  have endEx:=execute_sequence (sequenceProgram (program addresses) pairProgram) advance {s with pc:=0} _ f (16+1+22) t both hb ex
  have hm : f.memory=writes g.memory g.indices (cx g) (cy g) (radius g):=mem
  obtain ⟨lx,ux,ly,uy,wt,frame⟩:=wrote_words g.memory g.indices (target s) (cx g) (cy g) (radius g) dest
  rw [ih 48 (by decide)] at c linf
  rw [ih 45 (by decide)] at j linf
  refine ⟨_,_,endEx,halted_sequence _ _ _ hf,by omega,c,j,linf,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj;exact (ifm j (by omega)).trans (ih j (by omega))
  · intro j hj;exact (congrFun regs j).trans ((pair_frame g j hj).trans (congrFun rg j))
  · change f.memory _=_;rw [hm,lx,x,rd]
  · change f.memory _=_;rw [hm,ux,x,rd]
  · change f.memory _=_;rw [hm,ly,y,rd]
  · change f.memory _=_;rw [hm,uy,y,rd]
  · change f.memory _=_;rw [hm,wt,rd]
  · intro j hj;exact (congrFun hm j).trans ((frame j hj).trans (congrFun me j))

end NLARootAssemblyGridBuild
end
