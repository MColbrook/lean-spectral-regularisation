module

public import SpectralRegularisation.Implementation.RootTerminalRecurrentPencilWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentPenaltyLevelWork
public import SpectralRegularisation.Implementation.RootWeightedPencilConjugateWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentPenaltyPortsWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentBasisWork
public import SpectralRegularisation.Implementation.RootRepeatedPhysicalPencilWork
public import SpectralRegularisation.Implementation.RootWeightedPencilFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootTerminalExecution NLARootIndividualReference NLABalancedRecoveryStageSequence NLARootLiteralFirstSelection
  NLAExternalUniformMatrixBackend NLARootRecurrentPencil NLARootRecurrentPhase NLARootFirstIndividualPencil
open scoped Matrix.Norms.L2Operator

structure NormalizationPorts (n L : ℕ) (s f : MachineState) : Prop where
  dimension : f.indices 0=n
  level : f.indices 91010=L
  grows : s.indices 31≤f.indices 31
  kept : ∀ i, i ∈ [110012,110013,110014,110015,118000,120001,120002,120003,120004] → f.indices i=s.indices i
  memory : ∀ j,j<s.indices 31 → f.memory j=s.memory j
  conjugate_span : f.indices 126020+2*n≤f.indices 31
  conjugate : ∀ j : Fin n, NLAPolynomialDegree.readComplex f.memory (f.indices 126020) j.val=
    star (NLAPolynomialDegree.readComplex s.memory (s.indices 110013) j.val)

theorem recurrent_pencil_norm_ports {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend)
    {p : Parameters} {A B0 E : CMatrix p.n} {δ : ℝ} {seed : Program} {s b r scan next : MachineState}
    {i : Fin p.n} {v ticks : ℕ} (input : Result p.n A δ seed p s)
    (h : TerminalRescan p A B0 E b r scan) (frame : Frame b scan)
    (es : execute (rescanProgram sch be) v {s with pc:=0}=some scan) (hs : Halted (rescanProgram sch be) scan)
    (en : execute recurringDirections ticks {scan with pc:=0}=some next) (hn : Halted recurringDirections next)
    (dir : Directions p.n scan next i) :
    ∃ (j k : ℕ) (a last : MachineState),execute (recurringPenalty sch be) j {s with pc:=0}=some a ∧
      execute (recurringPencil sch be) (j+1+k) {s with pc:=0}=some last ∧ Halted (recurringPencil sch be) last ∧
      j≤v+ticks+80*(p.n+1)^2+17 ∧ k≤NLARootFirstIndividualPencil.clock p.n ∧
      let F0:=F p.n next
      let B1:=B p.n next
      let Q1:=B1.charpoly-(B1+F0).charpoly
      WeightedInputs p.n B1.charpoly Q1 p.radius (coefficient p E F0) last ∧
      (∀ z : ℂ,(B1+z • F0).charpoly=B1.charpoly-Polynomial.C z*Q1) ∧
      NLAExponentialWeightCoefficientProgram.coefficientInput last=coefficient p E F0 ∧ PencilFrame p.n a last ∧
      a.memory=next.memory ∧ (∀ i,NLARootRecurrentPenalty.pencilPort i → i≠91010 → a.indices i=next.indices i) ∧ NormalizationPorts p.n p.L next last := by
  obtain ⟨j,_,a,ep,hp,ct,_,_,mem,ix,level,rad,coeff⟩:=recurrent_penalty_level sch be input h frame es hs en hn dir
  let g:=recurrent_basis h frame
  have I (l : ℕ) (hl : NLARootRecurrentPenalty.pencilPort l) (nl : l≠91010) := ix l hl nl
  have ce (l : ℕ) (hl : NLARootRecurrentPenalty.pencilPort l) (nl : l≠91010) : NLARootRecurrentPencil.col p.n a l=NLARootRecurrentPencil.col p.n next l:=by
    unfold NLARootRecurrentPencil.col
    rw [mem,I l hl nl]
  have nd: a.indices 0=p.n:=(I _ (by decide) (by decide)).trans dir.dimension
  have nl : nodes p.n a=nodes p.n scan:=by
    have e : nodes p.n a=nodes p.n next:=by
      funext j
      change NLAPolynomialDegree.readComplex a.memory (a.indices 120004) j.val=NLAPolynomialDegree.readComplex next.memory (next.indices 120004) j.val
      rw [mem,I 120004 (by decide) (by decide)]
    exact e.trans (old_nodes dir g.live.nodes)
  have live : a.indices 120004+2*p.n≤a.indices 31:=by
    rw [I _ (by decide) (by decide),I 31 (by decide) (by decide),dir.current_nodes];exact g.live.nodes.trans dir.grows
  have sp (l : ℕ) (lo : 110012≤l) (hi:l≤110015) (pk:NLARootRecurrentPenalty.pencilPort l) :
      a.indices l+2*p.n≤a.indices 31:=by
    rw [I l pk (by omega),I 31 (by decide) (by decide)];exact dir.spans _ lo hi
  have xs:=sp 110012 (by decide) (by decide) (by decide)
  have ys:=sp 110013 (by decide) (by decide) (by decide)
  have bound (j : Fin p.n) : ‖nodes p.n a j‖≤2:=by rw [nl];exact g.node_norm j
  have bn : B p.n next=matrix p.n scan 120001:=old_matrix dir _ dir.current_B (by simpa only [Nat.mul_assoc] using g.live.current)
  have left : NLARootRecurrentPencil.col p.n a 110012=(matrix p.n scan 120003).mulVec (NLARootRecurrentPencil.col p.n a 110014):=by
    rw [ce 110012 (by decide) (by decide),ce 110014 (by decide) (by decide)]
    exact dir.coordinates_left
  have right : NLARootRecurrentPencil.col p.n a 110013=vecMul (NLARootRecurrentPencil.col p.n a 110015) (matrix p.n scan 120002):=by
    rw [ce 110013 (by decide) (by decide),ce 110015 (by decide) (by decide)]
    exact dir.coordinates_right
  obtain ⟨k,last,ek,hk,ck,val,words,linear⟩:=physical_pencil a nd live xs ys bound
    (B p.n next) (matrix p.n scan 120002) (matrix p.n scan 120003) g.xw g.wx
    (by rw [bn,nl];exact g.diag) left right
  have Fw : rowOuter (NLARootRecurrentPencil.col p.n a 110014) (NLARootRecurrentPencil.col p.n a 110015)=F p.n next:=by
    rw [ce 110014 (by decide) (by decide),ce 110015 (by decide) (by decide)];rfl
  rw [Fw] at words linear
  have fr:=pencil_frame a last nd live xs ys bound ek hk
  have actual:=val.trans coeff
  have inp : WeightedInputs p.n (B p.n next).charpoly (Q p.n next) p.radius (coefficient p E (F p.n next)) last:=
    ⟨fr.dimension,fr.radius.trans rad,by rw [actual,sub_self,norm_zero];norm_num,
      (B p.n next).charpoly_monic,by rw [bn];exact g.simple,(p_properties _ _).2,q_degree _ _ (by have:=p.order;omega),
      fr.p_live,fr.q_live,fr.node_live,fun j hj=>(words j hj).1,fun j hj=>(words j hj).2.2⟩
  have whole:=execute_sequence _ _ _ _ _ _ _ ep hp ek
  obtain ⟨span,wordsY⟩:=pencil_conjugate a last nd live xs ys bound ek hk
  have kept (i : ℕ) (hi : i∈[110012,110013,110014,110015,118000,120001,120002,120003,120004]) : last.indices i=next.indices i:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    apply (fr.kept i (by omega) (by omega) (by omega)).trans
    apply ix
    · simp only [NLARootRecurrentPenalty.pencilPort,List.mem_cons,List.not_mem_nil,or_false];omega
    · omega
  have a31:=ix 31 (by decide) (by decide)
  have carry : NormalizationPorts p.n p.L next last:=by
    refine ⟨fr.dimension,(fr.kept 91010 (by decide) (by decide) (by decide)).trans level,a31 ▸ fr.grows,kept,?_,span,?_⟩
    · intro j hj
      exact (fr.memory j (a31 ▸ hj)).trans (congrFun mem j)
    · intro j
      rw [wordsY j,mem,ix 110013 (by decide) (by decide)]
  exact ⟨j,k,a,_,ep,whole,halted_sequence _ _ _ hk,ct,ck,{inp with},linear,actual,{fr with},mem,ix,{carry with}⟩
end NLARootTerminalContinuation
end
