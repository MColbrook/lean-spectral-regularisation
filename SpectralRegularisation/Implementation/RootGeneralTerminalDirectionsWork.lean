module

public import SpectralRegularisation.Implementation.RootTerminalLoopDirectionsWork
public import SpectralRegularisation.Implementation.RootTerminalLoopScanWork

public import SpectralRegularisation.Implementation.RootFixedRecurrentDirectionsWork

@[expose] public section


/-! The argmax, energy estimates, normalized nominal vectors and adjusted directions use the proofs in RootTerminalRescanArgmaxWork, RootFixedRecurrentEstimatesWork, RootFixedRecurrentNominalsWork and RootFixedRecurrentDirectionsWork, respectively. Their inputs are the portable observations of an arbitrary installed physical scan. -/

noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLARootTerminalDirection
  NLARootIndividualReference NLAIndividualReferenceSelector
open scoped Matrix.Norms.L2Operator

theorem loop_terminal_rescan_argmax_terminal {p : Parameters} {b r s : MachineState}
    (h : LoopScan p b r s) (terminal : ¬accelerated p) (bad : s.indices 114013≠0) :
    ∃ (t : ℕ) (f : MachineState) (i : Fin p.n),
      execute scanProgram t {s with pc:=0}=some f ∧ Halted scanProgram f ∧
      t≤12*p.n+10 ∧ f.indices 4=i.val ∧ f.indices 0=p.n ∧ f.memory=s.memory ∧
      (∀ k,7≤k → f.indices k=s.indices k) ∧ (∀ j,5≤j → f.registers j=s.registers j) ∧
      (∀ k : Fin p.n,score r k≤score r i) ∧ (Qterm p)^2<score r i ∧
      Qterm p<‖basisProjector (physicalX p.n b) (physicalW p.n b) i‖ /
        NLASpectralBounds.nearestGap (physicalValues p.n b) i := by
  classical
  have hn:=p.order
  have dims:=h.dimension
  let prep : MachineState:={s with pc:=2,indices:=Function.update (Function.update s.indices 6 0) 5 (s.indices 114011)}
  have er : execute prepareScan 2 {s with pc:=0}=some prep:=by simp [execute,step,prepareScan,prep]
  have hr : Halted prepareScan prep:=rfl
  let v : ℕ→ℂ:=fun j=>NLAPolynomialDegree.readComplex s.memory (s.indices 114011) j
  have nv (k : Fin p.n) : ‖v k‖=score r k:=h.score_norm k
  obtain ⟨t,u,j,run,halt,cost,jn,jout,_,maximal,_,memory,dim,_,indices,regs⟩:=
    NLAComplexArgmax.argmax_correct p.n (s.indices 114011) (by omega) v {prep with pc:=0} rfl
      (by simpa [prep] using dims) (by simp [prep]) (by intro k hk;exact ⟨rfl,rfl⟩)
  let i : Fin p.n:=⟨j,jn⟩
  have maxI (k : Fin p.n) : score r k≤score r i:=by rw [←nv k,←nv i];exact maximal k k.isLt
  have badCount' : badCount r≠0:=by rwa [←h.raw_bad]
  let violations := (List.range (r.indices 0)).filter (fun k=>decide ((r.registers 114001)^2<score r k))
  have ne : violations≠[]:=by intro he;apply badCount';change violations.length=0;rw [he];rfl
  have member:=List.mem_filter.mp (List.head_mem ne)
  have valid : violations.head ne<p.n:=h.raw_dimension ▸ (List.mem_range.mp member.1)
  let chosen : Fin p.n:=⟨violations.head ne,valid⟩
  have raw : (r.registers 114001)^2<score r chosen:=of_decide_eq_true member.2
  rw [h.threshold] at raw
  have vio:=raw.trans_le (maxI chosen)
  have sq:=vio
  rw [h.scores] at sq
  have gp:=(NLASpectralBounds.nearestGap_positive_attained_minimum _ h.injective i
    (NLASpectralBounds.fin_has_other_index p.order i)).1
  refine ⟨_,_,i,execute_sequence _ _ _ _ _ _ _ er hr run,halted_sequence _ _ _ halt,
    by omega,jout,dim,memory,?_,regs,maxI,vio,?_⟩
  · intro k hk
    exact (indices k hk).trans (by simp [prep,Function.update_of_ne (by omega : k≠5),Function.update_of_ne (by omega : k≠6)])
  · exact (sq_lt_sq₀ (div_nonneg (by norm_num) p.radius_positive.le) (div_nonneg (norm_nonneg _) gp.le)).mp sq
end NLARootTerminalContinuation
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootTerminalDirection NLARootTerminalNorm NLARootIndividualReference NLAIndividualCoordinateAdjustment
  NLANaturalIndexCode NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator

theorem loop_fixed_recurrent_estimates_terminal {p : Parameters} {b r s : MachineState}
    (fit : InstalledNorms p b) (h : LoopScan p b r s) (terminal : ¬accelerated p) (bad : s.indices 114013≠0)
    (words : ∀ i : Fin p.n,
      NLAPolynomialDegree.readComplex s.memory (s.indices 114002) i.val=(columnNormSq p.n b i:ℂ) ∧
      NLAPolynomialDegree.readComplex s.memory (s.indices 114003) i.val=(rowNormSq p.n b i:ℂ)) :
    ∃ (ticks : ℕ) (f : MachineState) (i : Fin p.n),
      execute measureProgram ticks {s with pc:=0}=some f ∧ Halted measureProgram f ∧
      ticks≤12*p.n+16*recurringBits p+76 ∧ f.memory=s.memory ∧ f.indices 4=i.val ∧ f.indices 0=p.n ∧
      (∀ k,7≤k → k≠129010 → k≠120010 → k≠120011 → f.indices k=s.indices k) ∧
      (∀ k,8≤k → k≠129031 → k≠129032 → f.registers k=s.registers k) ∧
      Qterm p<‖basisProjector (physicalX p.n b) (physicalW p.n b) i‖ /
        NLASpectralBounds.nearestGap (physicalValues p.n b) i ∧
      length ((physicalW p.n b) i)≤f.registers 129031 ∧
      f.registers 129031≤(101/100)*length ((physicalW p.n b) i) ∧
      length (fun j=>physicalX p.n b j i)≤f.registers 129032 ∧
      f.registers 129032≤(101/100)*length (fun j=>physicalX p.n b j i) := by
  obtain ⟨t,q,i,es,hs,tc,qi,qn,qm,qk,qr,_,_,violate⟩:=loop_terminal_rescan_argmax_terminal h terminal bad
  let a:=binding q
  have setup:=program_correct energyPorts {q with pc:=0} rfl
  have exs : execute (program energyPorts) 3 {q with pc:=0}=some a:=setup.1
  have hhs : Halted (program energyPorts) a:=setup.2.1
  have am : a.memory=q.memory:=run_memory _ _
  have ar : a.registers=q.registers:=run_reals _ _
  have ab (j : ℕ) (h6 : j≠6) (h10 : j≠120010) (h11 : j≠120011) : a.indices j=q.indices j:=by
    simp [a,binding,energyPorts,run,applyAssignment,destination,value,Function.update_apply,h6,h10,h11]
  have xptr : a.indices 120010=q.indices 114002:=by
    simp [a,binding,energyPorts,run,applyAssignment,destination,value,Function.update_apply]
  have yptr : a.indices 120011=q.indices 114003:=by
    simp [a,binding,energyPorts,run,applyAssignment,destination,value,Function.update_apply]
  let u:={a with pc:=0}
  have uq : energy true u=rowNormSq p.n b i:=by
    change a.memory (a.indices 120011+2*a.indices 4)=_
    rw [am,qm,yptr,qk _ (by decide),ab _ (by decide) (by decide) (by decide),qi]
    exact congrArg Complex.re (words i).2
  have ux : energy false u=columnNormSq p.n b i:=by
    change a.memory (a.indices 120010+2*a.indices 4)=_
    rw [am,qm,xptr,qk _ (by decide),ab _ (by decide) (by decide) (by decide),qi]
    exact congrArg Complex.re (words i).1
  let bits:=recurringBits p
  obtain ⟨wp,wh,wl,xp,xh,xl⟩:=recurrent_fixed_window p b fit h.left_inverse i
  obtain ⟨t1,mid,e1,h1,c1,rl,ru,rm,rk,rg⟩:=one_correct true bits u rfl (uq ▸ wp) (uq ▸ wh) (uq ▸ wl)
  let v:={mid with pc:=0}
  have vx : energy false v=columnNormSq p.n b i:=by
    change mid.memory (mid.indices 120010+2*mid.indices 4)=_
    rw [rm,rk _ (by decide),rk _ (by decide)];exact ux
  obtain ⟨t2,z,e2,h2,c2,zl,zu,zm,zk,zg⟩:=one_correct false bits v rfl (vx ▸ xp) (vx ▸ xh) (vx ▸ xl)
  have both:=execute_sequence _ _ _ _ _ _ _ e1 h1 e2
  have bothH:=halted_sequence (oneProgram true) (oneProgram false) _ h2
  have after:=execute_sequence _ _ _ _ _ _ _ exs hhs both
  have afterH:=halted_sequence (program energyPorts) _ _ bothH
  have keep : z.registers 129031=mid.registers 129031:=zg _ (by decide) (by decide)
  refine ⟨t+1+(3+1+(t1+1+t2)),_,i,execute_sequence _ _ _ _ _ _ _ es hs after,halted_sequence _ _ _ afterH,
    by dsimp only [bits] at c1 c2;omega,zm.trans (rm.trans (am.trans qm)),
    (zk _ (by decide)).trans ((rk _ (by decide)).trans ((ab _ (by decide) (by decide) (by decide)).trans qi)),
    (zk _ (by decide)).trans ((rk _ (by decide)).trans ((ab _ (by decide) (by decide) (by decide)).trans qn)),?_,?_,violate,?_,?_,?_,?_⟩
  · intro j lo hi h10 h11
    exact (zk j hi).trans ((rk j hi).trans ((ab j (by omega) h10 h11).trans (qk j lo)))
  · intro j lo rw rx
    exact (zg j lo rx).trans ((rg j lo rw).trans ((congrFun ar j).trans (qr j (by omega))))
  · change _≤z.registers 129031
    rw [keep];rwa [uq] at rl
  · change z.registers 129031≤_
    rw [keep];rwa [uq] at ru
  · change _≤z.registers 129032
    rwa [vx] at zl
  · change z.registers 129032≤_
    rwa [vx] at zu
end NLARootTerminalContinuation
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLARootTerminalDirection NLARootTerminalNominal
  NLARootRecurrentSelector NLARootIndividualReference NLAIndividualCoordinateAdjustment NLAIndividualMatrixVector
  NLANaturalIndexCode NLARootInstalledArrayViews
open scoped Matrix.Norms.L2Operator

theorem loop_fixed_recurrent_nominals_terminal {p : Parameters} {b r s : MachineState}
    (fit : InstalledNorms p b) (h : LoopScan p b r s) (frame : Frame b s) (terminal : ¬accelerated p) (bad : s.indices 114013≠0)
    (words : ∀ i : Fin p.n,
      NLAPolynomialDegree.readComplex s.memory (s.indices 114002) i.val=(columnNormSq p.n b i:ℂ) ∧
      NLAPolynomialDegree.readComplex s.memory (s.indices 114003) i.val=(rowNormSq p.n b i:ℂ)) :
    ∃ (ticks : ℕ) (f : MachineState) (i : Fin p.n),
      execute recurringNominals ticks {s with pc:=0}=some f ∧ Halted recurringNominals f ∧
      ticks≤178*p.n+16*recurringBits p+234 ∧
      Qterm p<‖basisProjector (matrix p.n s 120002) (matrix p.n s 120003) i‖ /
        NLASpectralBounds.nearestGap (nodes p.n s) i ∧ SourceNominals p.n s f i := by
  let n:=p.n
  obtain ⟨q,v,i,eqv,hv,qc,vm,vi,vn,vk,_,violate,wl,wu,xl,xu⟩:=loop_fixed_recurrent_estimates_terminal fit h terminal bad words
  obtain ⟨_,_,xe,we,le⟩:=read_after_selector frame h.spans
  have x0 : matrix n s 120002=physicalX n b:=(matrix_words s (s.indices 120002) n).trans xe
  have w0 : matrix n s 120003=physicalW n b:=(matrix_words s (s.indices 120003) n).trans we
  have l0 : nodes n s=physicalValues n b:=le
  rw [←x0,←w0,←l0] at violate
  rw [←w0] at wl wu
  rw [←x0] at xl xu
  have wx : matrix n s 120003*matrix n s 120002=1:=by rw [w0,x0];exact h.left_inverse
  have xspan : s.indices 120002+2*(n*n) ≤ s.indices 31:=by
    rw [frame.ports _ (by decide)];simpa only [Nat.mul_assoc] using h.spans.right.trans frame.grows
  have wspan : s.indices 120003+2*(n*n) ≤ s.indices 31:=by
    rw [frame.ports _ (by decide)];simpa only [Nat.mul_assoc] using h.spans.inverse.trans frame.grows
  let v0:={v with pc:=0}
  let a:=run cache v0
  have ec:=program_correct cache v0 rfl
  have ma : a.memory=s.memory := (run_memory _ _).trans vm
  have ra : a.registers=v.registers:=run_reals _ _
  have xptr:=vk 120002 (by decide) (by decide) (by decide) (by decide)
  have wptr:=vk 120003 (by decide) (by decide) (by decide) (by decide)
  have top:=vk 31 (by decide) (by decide) (by decide) (by decide)
  have bptr:=vk 120001 (by decide) (by decide) (by decide) (by decide)
  have lptr:=vk 120004 (by decide) (by decide) (by decide) (by decide)
  have wtptr:=vk 114012 (by decide) (by decide) (by decide) (by decide)
  have ports : a.indices 129020=n ∧ a.indices 129021=i.val ∧ a.indices 129022=s.indices 120002 ∧
      a.indices 129023=s.indices 120003 ∧ a.indices 129024=s.indices 31 ∧
      a.indices 129025=s.indices 120001 ∧ a.indices 129026=s.indices 120004 ∧ a.indices 129027=s.indices 114012 := by
    simp [a,v0,n,run,cache,applyAssignment,destination,value,vi,vn,xptr,wptr,top,bptr,lptr,wtptr]
  obtain ⟨an,ai,ax,aw,af,ab,al,atb⟩:=ports
  have pr:=one_le_basisProjector_norm (matrix n s 120002) (matrix n s 120003) wx i
  rw [NLAIndividualCoordinateAdjustment.projector_sqrt_norm] at pr
  change 1≤length ((matrix n s 120003) i)*length (fun j=>matrix n s 120002 j i) at pr
  have pos (y z : ℝ) (yz : 1≤y*z) (yn : 0≤y) : 0<y :=
    lt_of_le_of_ne yn (by intro e;rw [←e,zero_mul] at yz;norm_num at yz)
  have wp := (pos _ _ pr (Real.sqrt_nonneg _)).trans_le wl
  have xp := (pos _ _ (by rwa [mul_comm] at pr) (Real.sqrt_nonneg _)).trans_le xl
  let a0:={a with pc:=0}
  have hn : 1≤n:=by have hh:=p.order;dsimp only [n];omega
  obtain ⟨z,b,eb,hb,zc,bm,bi,br,bw,bx⟩:=pair_correct n hn i (s.indices 120002) (s.indices 120003)
    (s.indices 31) _ _ a0 rfl an ai ax aw af (congrFun ra 129031) (congrFun ra 129032)
    xspan wspan wp xp
  have run1:=execute_sequence _ _ _ _ _ _ _ (show execute (program cache) 9 v0=some a from ec.1) ec.2.1 eb
  have halt1:=halted_sequence (program cache) pairProgram _ hb
  have xr : b.registers 129032=v.registers 129032:=(br _ (by decide)).trans (congrFun ra _)
  have wr : b.registers 129031=v.registers 129031:=(br _ (by decide)).trans (congrFun ra _)
  refine ⟨q+1+(9+1+z),_,i,execute_sequence _ _ _ _ _ _ _ eqv hv run1,halted_sequence _ _ _ halt1,
    by omega,violate,?_⟩
  refine ⟨(bi _ (by decide)).trans an,(bi _ (by decide)).trans ai,(bi _ (by decide)).trans ax,
    (bi _ (by decide)).trans aw,(bi _ (by decide)).trans af,(bi _ (by decide)).trans ab,
    (bi _ (by decide)).trans al,(bi _ (by decide)).trans atb,
    fun k hk=>(bm k hk).trans (congrFun ma k),wr ▸ wl,wr ▸ wu,xr ▸ xl,xr ▸ xu,?_,?_⟩
  · change readVector n b.memory _=nominal _ (b.registers 129031)
    rw [wr,bw]
    change nominal ((NLAMatrixMemoryRefinement.readMatrix a.memory _ n) i) _=_
    rw [ma];rfl
  · change readVector n b.memory _=nominal _ (b.registers 129032)
    rw [xr,bx]
    change nominal (fun j=>NLAMatrixMemoryRefinement.readMatrix a.memory _ n j i) _=_
    rw [ma];rfl
end NLARootTerminalContinuation
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLARootLocalStagePotential
  NLARootTerminalExecution NLARootTerminalDirection NLARootTerminalAdjust NLARootTerminalNominal NLARootLiteralFirstSelection
  NLAIndividualAllocatedDirectionsState NLAIndividualAllocatedDirectionsExecution NLAIndividualMatrixVector NLAIndividualCoordinateAdjustment
  NLAMatrixMemoryRefinement NLARootRecurrentSelector NLARootIndividualReference NLARootInstalledArrayViews
open scoped Matrix.Norms.L2Operator

theorem loop_fixed_recurrent_directions_terminal {p : Parameters} {b r s : MachineState}
    (fit : InstalledNorms p b) (h : LoopScan p b r s) (frame : Frame b s) (terminal : ¬accelerated p) (bad : s.indices 114013≠0)
    (words : ∀ i : Fin p.n,
      NLAPolynomialDegree.readComplex s.memory (s.indices 114002) i.val=(columnNormSq p.n b i:ℂ) ∧
      NLAPolynomialDegree.readComplex s.memory (s.indices 114003) i.val=(rowNormSq p.n b i:ℂ)) :
    ∃ (ticks : ℕ) (f : MachineState) (i : Fin p.n),
      execute recurringDirections ticks {s with pc:=0}=some f ∧ Halted recurringDirections f ∧
      ticks ≤ NLAIndividualAllocatedDirectionsProgram.headerAssignments.length+500*(p.n+1)^2+178*p.n+16*recurringBits p+255 ∧
      Qterm p<‖basisProjector (matrix p.n s 120002) (matrix p.n s 120003) i‖ /
        NLASpectralBounds.nearestGap (nodes p.n s) i ∧ Directions p.n s f i := by
  let n:=p.n
  obtain ⟨u,v,i,ev,hv,cu,violate,nom⟩:=loop_fixed_recurrent_nominals_terminal fit h frame terminal bad words
  obtain ⟨_,_,xe,we,_⟩:=read_after_selector frame h.spans
  have x0 : matrix n s 120002=physicalX n b:=(matrix_words s (s.indices 120002) n).trans xe
  have w0 : matrix n s 120003=physicalW n b:=(matrix_words s (s.indices 120003) n).trans we
  have xw : matrix n s 120002*matrix n s 120003=1:=by rw [x0,w0];exact h.right_inverse
  have wx : matrix n s 120003*matrix n s 120002=1:=by rw [w0,x0];exact h.left_inverse
  have xs : s.indices 120002+2*(n*n) ≤ s.indices 31:=by
    rw [frame.ports _ (by decide)];simpa only [Nat.mul_assoc] using h.spans.right.trans frame.grows
  have ws : s.indices 120003+2*(n*n) ≤ s.indices 31:=by
    rw [frame.ports _ (by decide)];simpa only [Nat.mul_assoc] using h.spans.inverse.trans frame.grows

  obtain ⟨ea,ha,ports,mem,regs⟩:=args_correct nom
  let a:={NLARootTerminalAdjust.prepared v with pc:=0}
  have abi : Bound n s a:={ports with}
  have ord : 2 ≤ n:=p.order
  obtain ⟨k,f,ef,hf,ck,ad⟩:=adjust_correct a rfl (by rw [abi.dim];omega)
    (by rw [abi.x,abi.dim,abi.front];have:=xs;omega)
    (by rw [abi.w,abi.dim,abi.front];have:=ws;omega)
    (by rw [abi.usrc,abi.dim,abi.front];omega) (by rw [abi.vsrc,abi.dim,abi.front];omega)
  have inner:=execute_sequence _ _ _ _ _ _ _ ea ha ef
  have hh:=halted_sequence (NLANaturalIndexCode.program args) adjustProgram _ hf
  rw [abi.dim] at ck
  dsimp only [n] at ck
  refine ⟨u+1+(19+1+k),_,i,execute_sequence _ _ _ _ _ _ _ ev hv inner,halted_sequence _ _ _ hh,
    by omega,violate,?_⟩
  exact { directions_of_run nom abi regs mem ad xs ws
    xw wx with }

end NLARootTerminalContinuation
end
