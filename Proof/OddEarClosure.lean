module
import all OddParityEar
import all Erdos556External.ActualBipartiteLayers
import all Erdos556.OddReturn
import all Erdos556External.ExteriorStrictQuarter
import all Erdos556External.MultipleLayerBudget
import all Erdos556External.ActualLargeCutWithoutUpper
import all Erdos556External.BalancedCutProduct
import all Erdos556External.JoinAtPathEndpoint

/-! A parity obstruction for two-connected non-bipartite graphs. -/
namespace Erdos556External.OddEarRecruit
open RamseyC9 Erdos556.OddWindows
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {n : Nat} {G : Graph n} {S T : Set (Fin n)}

structure Chain (G : Graph n) where
  len : Nat
  node : Nat → Fin n
  step : ∀ i,i<len → G.Adj (node i) (node (i+1))
  simple : ∀ i j,i<j → j≤len → node i ≠ node j

def Chain.first (P : Chain G) := P.node 0
def Chain.last (P : Chain G) := P.node P.len

structure Ear (G : Graph n) (S : Set (Fin n)) extends Chain G where
  positive : 0<len
  start : toChain.first∈S
  finish : toChain.last∈S
  outside : ∀ i,0< i → i<len → node i∉S

def phase (c : Bool) := if c then (1:Nat) else 0

def Coherent (G : Graph n) (S : Set (Fin n)) (tag : Fin n → Bool) : Prop :=
  ∀ P : Ear G S,(phase (tag P.first)+P.len)%2=phase (tag P.last)%2

variable {tag : Fin n→Bool}

structure Wing (G : Graph n) (S T : Set (Fin n)) (tag : Fin n→Bool)
    (x : Fin n) extends Chain G where
  start : toChain.first∈S
  finish : toChain.last=x
  inside : ∀ i,i≤len → node i∈T
  outside : ∀ i,0< i → i≤len → node i∉S
  colour : (phase (tag toChain.first)+len)%2=phase (tag x)%2

def Apart (P Q : Chain G) : Prop :=
  ∀ i j,i≤P.len → j≤Q.len → P.node i≠Q.node j

theorem preserve (h : Coherent G S tag) (inside : S⊆T)
    (P : Ear G T) (A : Wing G S T tag P.first) (B : Wing G S T tag P.last)
    (sep : Apart A.toChain B.toChain) :
    (phase (tag P.first)+P.len)%2=phase (tag P.last)%2 := by
  let m:=A.len+P.len
  let len:=m+B.len
  let f (i : Nat) := if i≤A.len then A.node i else if i<m then P.node (i-A.len) else B.node (len-i)
  have pos := P.positive
  have p0 : P.node 0=A.node A.len := A.finish.symm
  have p1 : P.node P.len=B.node B.len := B.finish.symm
  have la : A.len<m := by unfold m;omega
  have ml : m≤len := by unfold len;omega
  have front (i) (small : i≤A.len) : f i=A.node i := by simp [f,small]
  have back (i) (big : m≤ i) : f i=B.node (len-i) := by
    unfold f;rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  have middle (i) (l : A.len≤ i) (r : i≤m) : f i=P.node (i-A.len) := by
    by_cases a : i=A.len
    · subst i; rw [front _ le_rfl,Nat.sub_self,p0]
    by_cases b : i=m
    · subst i; rw [back _ le_rfl,show len-m=B.len by unfold len;omega,
        show m-A.len=P.len by unfold m;omega,p1]
    unfold f;rw [ite_eq_right (by omega),ite_eq_left (by omega)]
  have hx (i) (l : A.len< i) (r : i<m) : P.node (i-A.len)∉T :=
    P.outside _ (by omega) (by unfold m at r;omega)
  have links (i) (below : i<len) : G.Adj (f i) (f (i+1)) := by
    by_cases a : i<A.len
    · rw [front _ (by omega),front _ (by omega)]
      exact A.step i a
    by_cases b : i<m
    · rw [middle _ (by omega) (by omega),middle _ (by omega) (by omega),
        show i+1-A.len=i-A.len+1 by omega]
      exact P.step _ (by unfold m at b;omega)
    rw [back _ (by omega),back _ (by omega),show len-i=len-(i+1)+1 by omega]
    exact G.symmetric (B.step _ (by unfold len at *;omega))
  have inj (i j) (lt : i<j) (le : j≤len) : f i≠f j := by
    intro eq
    unfold f at eq
    split_ifs at eq with e1 e2 e3 e4 <;> first
      | omega
      | exact A.simple i j lt (by omega) eq
      | exact hx j (by omega) (by omega) (eq ▸ A.inside i (by omega))
      | exact sep _ _ (by omega) (by unfold len at *;omega) eq
      | exact P.simple _ _ (by omega) (by unfold m at *;omega) eq
      | exact hx i (by omega) (by omega) (eq.symm ▸ B.inside (len-j) (by unfold len at *;omega))
      | exact B.simple _ _ (by omega) (by unfold len at *;omega) eq.symm
  have first : f 0=A.first := front _ (by omega)
  have last : f len=B.first := by rw [back _ ml,Nat.sub_self];rfl
  let Q : Ear G S := {
    len:=len, node:=f, step:=links, simple:=inj, positive:=by omega
    start:=show f 0∈S from first.symm ▸ A.start, finish:=show f len∈S from last.symm ▸ B.start
    outside:=by
      intro i low high
      unfold f
      split_ifs
      · exact A.outside _ low (by omega)
      · exact fun mem=>hx i (by omega) (by omega) (inside mem)
      · exact B.outside _ (by omega) (by unfold len at *;omega) }
  have step := h Q
  change (phase (tag (f 0))+len)%2=phase (tag (f len))%2 at step
  rw [first,last] at step
  have a := A.colour
  have b := B.colour
  unfold len m at step
  omega

def zeroWing (tag : Fin n→Bool) (x : Fin n) (old : x∈S) (included : S⊆T) :
    Wing G S T tag x where
  len:=0
  node:=fun _=>x
  step:=fun _ h=>by omega
  simple:=fun _ _ h l=>by omega
  start:=old
  finish:=rfl
  inside:=fun _ _=>included old
  outside:=fun _ h l=>by omega
  colour:=by simp [Chain.first]

def grow (P : Ear G S) := S∪{x | ∃ j,0<j ∧ j<P.len ∧ P.node j=x}

theorem listed (P : Ear G S) (i) (le : i≤P.len) : P.node i∈grow P := by
  by_cases first : i=0
  · subst i;exact Or.inl P.start
  by_cases last : i=P.len
  · subst i;exact Or.inl P.finish
  exact Or.inr ⟨i,by omega,by omega,rfl⟩

def leftWing (P : Ear G S) (i) (le : i<P.len)
    (col : (phase (tag P.first)+i)%2=phase (tag (P.node i))%2) :
    Wing G S (grow P) tag (P.node i) where
  len:=i
  node:=P.node
  step:=fun _ h=>P.step _ (by omega)
  simple:=fun a b h l=>P.simple a b h (by omega)
  start:=P.start
  finish:=rfl
  inside:=fun j hj=>listed P j (by omega)
  outside:=fun _ h l=>P.outside _ h (by omega)
  colour:=col

def rightWing (P : Ear G S) (i) (lo : 0< i) (le : i<P.len)
    (col : (phase (tag P.last)+(P.len-i))%2=phase (tag (P.node i))%2) :
    Wing G S (grow P) tag (P.node i) where
  len:=P.len-i
  node:=fun j=>P.node (P.len-j)
  step:=by
    intro j h
    rw [show P.len-j=P.len-(j+1)+1 by omega]
    exact G.symmetric (P.step _ (by omega))
  simple:=fun a b h l=>Ne.symm (P.simple (P.len-b) (P.len-a) (by omega) (by omega))
  start:=P.finish
  finish:=congrArg P.node (show P.len-(P.len-i)=i by omega)
  inside:=fun j hj=>listed P _ (by omega)
  outside:=fun _ h l=>P.outside _ (by omega) (by omega)
  colour:=col

private theorem distinct (P : Ear G S) {i j} (a : i≤P.len) (b : j≤P.len)
    (eq : P.node i=P.node j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (P.simple i j h b eq)
  · exact h
  exact False.elim (P.simple j i h a eq.symm)

theorem enlarge (h : Coherent G S tag) (P : Ear G S) :
    ∃ tag' : Fin n→Bool, Coherent G (grow P) tag' := by
  classical
  let In (x : Fin n) : Prop := ∃ i,0< i ∧ i<P.len ∧ P.node i=x
  let mark (i : Nat) := decide ((phase (tag P.first)+i)%2=1)
  let σ (x : Fin n) := if hx : In x then mark (Classical.choose hx) else tag x
  have included : S⊆grow P := fun _ hx=>Or.inl hx
  have original (x) (mem : x∈S) : σ x=tag x := by
    have miss : ¬In x := by
      rintro ⟨i,lo,hi,rfl⟩
      exact P.outside i lo hi mem
    simp only [σ,dite_eq_right miss]
  have old : Coherent G S σ := by
    intro Q
    rw [original _ Q.start,original _ Q.finish]
    exact h Q
  have painted (i) (a : 0< i) (b : i<P.len) :
      (phase (σ P.first)+i)%2=phase (σ (P.node i))%2 := by
    have mem : In (P.node i) := ⟨i,a,b,rfl⟩
    have eq : σ (P.node i)=mark i := by
      rw [show σ (P.node i)=mark (Classical.choose mem) by simp [σ,mem]]
      exact congrArg mark (distinct P (by have := (Classical.choose_spec mem).2.1;omega)
        (by omega) (Classical.choose_spec mem).2.2)
    rw [eq,original _ P.start]
    by_cases r : (phase (tag P.first)+i)%2=1
    · rw [show mark i=true from decide_eq_true r,r]
      decide
    rw [show mark i=false from decide_eq_false r,show phase false=0 by rfl]
    omega
  let L (i) (a : 0< i) (b : i<P.len) := leftWing P i b (painted i a b)
  let R (i) (a : 0< i) (b : i<P.len) := rightWing P (tag:=σ) i a b (by
    have := painted i a b
    have := old P
    omega)
  let W (x) (a : x∈S) := zeroWing (G:=G) σ x a included
  have plain (x y) (a : x∈S) (b : y∈S) (diff : x≠y) : Apart (W x a).toChain (W y b).toChain :=
    fun _ _ _ _=>diff
  have single (x) (mem : x∈S) (i) (a : 0< i) (b : i<P.len) :
      ∃ X : Wing G S (grow P) σ (P.node i),Apart (W x mem).toChain X.toChain := by
    by_cases first : x=P.first
    · refine ⟨R i a b,?_⟩
      intro u v _ le eq
      change v≤P.len-i at le
      change x=P.node (P.len-v) at eq
      exact P.simple 0 _ (by omega) (by omega) (first.symm.trans eq)
    refine ⟨L i a b,?_⟩
    intro u v _ le eq
    change v≤ i at le
    change x=P.node v at eq
    by_cases zero : v=0
    · subst v;exact first eq
    exact P.outside _ (by omega) (by omega) (eq ▸ mem)
  have two (i j) (a : 0< i) (b : i<P.len) (c : 0<j) (d : j<P.len) (ord : i<j) :
      Apart (L i a b).toChain (R j c d).toChain := by
    intro u v h1 h2
    change u≤ i at h1
    change v≤P.len-j at h2
    exact P.simple u (P.len-v) (by omega) (by omega)
  have swap {C D : Chain G} (a : Apart C D) : Apart D C := fun i j hi hj=>(a j i hj hi).symm
  have cast {x y : Fin n} (e : x=y) (A : Wing G S (grow P) σ x) :
      (e ▸ A : Wing G S (grow P) σ y).toChain=A.toChain := by subst y;rfl
  refine ⟨σ,?_⟩
  intro Q
  have diff : Q.first≠Q.last := Q.simple 0 Q.len Q.positive le_rfl
  rcases Q.start with x|⟨i,a,b,e⟩
  · rcases Q.finish with y|⟨j,c,d,f⟩
    · exact preserve old included Q (W _ x) (W _ y) (plain _ _ x y diff)
    obtain ⟨Y,far⟩ := single _ x j c d
    exact preserve old included Q (W _ x) (f ▸ Y) (by rw [cast];exact far)
  rcases Q.finish with y|⟨j,c,d,f⟩
  · obtain ⟨X,far⟩ := single _ y i a b
    exact preserve old included Q (e ▸ X) (W _ y) (by rw [cast];exact swap far)
  have ne : i≠j := by intro same;subst i;exact diff (e.symm.trans f)
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact preserve old included Q (e ▸ L i a b) (f ▸ R j c d)
      (by rw [cast,cast];exact two i j a b c d lt)
  exact preserve old included Q (e ▸ R i a b) (f ▸ L j c d)
    (by rw [cast,cast];exact swap (two j i c d a b gt))

private theorem crosses {n : Nat} (G : Graph n) (two : G.IsTwoConnected)
    (A : Set (Fin n)) {removed x y : Fin n} (xIn : x ∈ A) (yOut : y ∉ A)
    (xFresh : x ≠ removed) (yFresh : y ≠ removed) :
    ∃ u v, u ∈ A ∧ v ∉ A ∧ u ≠ removed ∧ v ≠ removed ∧ G.Adj u v := by
  obtain ⟨m,P,fresh⟩ := two.2 removed x y xFresh yFresh
  by_contra! none
  have inside (i : Nat) (bounded : i ≤ m) : P.vertex ⟨i,by omega⟩ ∈ A := by
    induction i with
    | zero => simpa only [P.first] using xIn
    | succ i ih =>
      let j : Fin m := ⟨i,by omega⟩
      have prev := ih (by omega)
      have edge := P.consecutive j
      change G.Adj (P.vertex ⟨i,by omega⟩) (P.vertex ⟨i+1,by omega⟩) at edge
      by_contra other
      exact none _ _ prev other (fresh _) (fresh _) edge
  have last : P.vertex (Fin.last m) ∈ A := inside m (Nat.le_refl m)
  exact yOut (by simpa only [P.last] using last)

theorem enter (two : G.IsTwoConnected) {a b z : Fin n}
    (first : a∈S) (other : b∈S) (diff : a≠b) (off : z∉S) :
    ∃ P : Ear G S,1<P.len := by
  obtain ⟨x,y,hx,hy,xb,_,xy⟩ := crosses G two S first off diff (fun e=>off (e.symm ▸ other))
  obtain ⟨m,P,fresh⟩ := two.2 x y b (fun e=>hy (e.symm ▸ hx)) xb.symm
  let v (i : Nat) := P.vertex ⟨min i m,by omega⟩
  have beg : v 0=y := by simpa only [v,Nat.zero_min] using P.first
  have ends : v m=b := by simp only [v,Nat.min_self];exact P.last
  have existsJ : ∃ j,j≤m ∧ v j∈S := ⟨m,le_rfl,ends.symm ▸ other⟩
  let j := Nat.find existsJ
  have hi : j≤m := (Nat.find_spec existsJ).1
  have atJ : v j∈S := (Nat.find_spec existsJ).2
  have pos : 0<j := by
    by_contra! bad
    exact hy (by rw [show j=0 by omega,beg] at atJ;exact atJ)
  let w := fun i : Nat=>if i=0 then x else v (i-1)
  have at0 : w 0=x := by simp [w]
  have atS (i) : w (i+1)=v i := by simp [w]
  have link (i) (small : i<j+1) : G.Adj (w i) (w (i+1)) := by
    cases i with
    | zero => rw [at0,atS,beg];exact xy
    | succ i =>
      rw [atS,atS]
      simp only [v,Nat.min_eq_left (by omega : i≤m),Nat.min_eq_left (by omega : i+1≤m)]
      exact P.consecutive ⟨i,by omega⟩
  have inj (i t) (lt : i<t) (le : t≤j+1) : w i≠w t := by
    intro eq
    cases t with
    | zero=>omega
    | succ t=>
      rw [atS] at eq
      cases i with
      | zero => rw [at0] at eq;exact fresh _ eq.symm
      | succ i =>
        rw [atS] at eq
        have same := congrArg Fin.val (P.injective eq)
        change min i m=min t m at same
        omega
  let ear : Ear G S := {
    len:=j+1, node:=w, step:=link, simple:=inj, positive:=by omega
    start:=show w 0∈S from at0.symm ▸ hx
    finish:=show w (j+1)∈S from (atS j).symm ▸ atJ
    outside:=by
      intro i lo high h
      cases i with
      | zero => omega
      | succ i =>
        rw [atS] at h
        exact Nat.find_min existsJ (show i<j by omega) ⟨by omega,h⟩ }
  exact ⟨ear,show 1<j+1 by omega⟩

theorem bipartite (two : G.IsTwoConnected) (coherent : Coherent G S tag)
    {a b : Fin n} (first : a∈S) (other : b∈S) (diff : a≠b) : G.Bipartite := by
  classical
  let Good (U : Set (Fin n)) := S⊆U ∧ ∃ σ,Coherent G U σ
  have valid : Good S := ⟨Set.Subset.rfl,tag,coherent⟩
  let candidates := Finset.univ.filter Good
  obtain ⟨U,inU,largest⟩ := Finset.exists_max_image candidates Set.ncard
    ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_univ _,valid⟩⟩
  obtain ⟨contains,σ,h⟩ := (Finset.mem_filter.mp inU).2
  have all (v : Fin n) : v∈U := by
    by_contra off
    obtain ⟨P,extra⟩ := enter two (contains first) (contains other) diff off
    have included : U⊆grow P := fun _ hx=>Or.inl hx
    have bigger : U⊂grow P := ⟨included,fun sub=>P.outside 1 (by decide) extra
      (sub (listed P 1 (by omega)))⟩
    have ready : Good (grow P) := ⟨contains.trans included,enlarge h P⟩
    exact Nat.not_lt_of_ge (largest (grow P) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ready⟩))
      (Set.ncard_lt_ncard bigger)
  refine ⟨σ,?_⟩
  intro x y xy same
  let P : Ear G U := {
    len:=1, node:=fun i=>if i=0 then x else y
    step:=by intro i lt;rw [show i=0 by omega];exact xy
    simple:=by
      intro i j lt le
      rw [show i=0 by omega,show j=1 by omega]
      change x≠y;exact fun eq=>G.loopless x (eq.symm ▸ xy)
    positive:=by decide
    start:=all _, finish:=all _
    outside:=fun _ lo hi=>by omega }
  have parity := h P
  change (phase (σ x)+1)%2=phase (σ y)%2 at parity
  rw [same] at parity
  omega

theorem unbalanced (two : G.IsTwoConnected) (odd : ¬G.Bipartite)
    {a b : Fin n} (first : a∈S) (other : b∈S) (diff : a≠b) (colour : Fin n→Bool) :
    ∃ P : Ear G S,(phase (colour P.first)+P.len)%2≠phase (colour P.last)%2 := by
  by_contra! miss
  exact odd (bipartite two miss first other diff)

#print axioms unbalanced
end Erdos556External.OddEarRecruit

namespace Erdos556External.OddEarBudget
open RamseyC9 Erdos556.OddWindows OddParityEar
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {n p : Nat}

theorem complete (G : Graph n) (vertices : List (Fin n)) :
    G.edgeCountIn vertices ≤ Nat.choose vertices.length 2 := by
  induction vertices with
  | nil => simp [Graph.edgeCountIn]
  | cons x xs ih =>
    have degree : G.degreeIn xs x ≤ xs.length := List.countP_le_length
    have step : Nat.choose (xs.length+1) 2=xs.length+Nat.choose xs.length 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ xs.length 1
    change G.degreeIn xs x+G.edgeCountIn xs ≤ Nat.choose (xs.length+1) 2
    rw [step]
    exact Nat.add_le_add degree ih

theorem sum_cap {V : Type} (values : V→Nat) (L : List V) (d : Nat)
    (few : ∀ x∈L,values x≤d) : (L.map values).sum≤d*L.length := by
  induction L with
  | nil=>simp
  | cons x xs ih =>
    have first := few x (List.mem_cons_self ..)
    have rest := ih (fun y hy=>few y (List.mem_cons_of_mem _ hy))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

def loss (r k : Nat) := (2*k-1) + 4*(r-(k+1))+Nat.choose (r-(k+1)) 2

theorem exterior (G : Graph n) {U : List (Fin n)} (distinct : U.Nodup)
    {P : Path G.Adj (p+1)} (minimal : Shortest U P) :
    p<U.length ∧ G.edgeCountIn U≤loss U.length p := by
  classical
  let C := labels P
  let W := U.filter (fun x=>decide (x∉C))
  have outside (x) (hx : x∈W) : x∈U ∧ x∉C := by simpa [W] using hx
  have subset : C⊆U := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact minimal.1 i
  have nd : C.Nodup := (List.nodup_finRange _).map P.injective
  have split : (W++C).Perm U := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr
      ⟨distinct.filter _,nd,fun x hx y hy eq=> (outside x hx).2 (eq.symm ▸ hy)⟩) distinct).mpr
    intro x
    rw [List.mem_append]
    constructor
    · exact fun e=>e.elim (fun hx=>(outside x hx).1) (fun hx=>subset hx)
    intro hx
    by_cases mem : x∈C
    · exact Or.inr mem
    exact Or.inl (List.mem_filter.mpr ⟨hx,decide_eq_true mem⟩)
  have size : W.length+(p+1)=U.length := by
    simpa only [List.length_append,C,labels,List.length_map,List.length_finRange] using split.length_eq
  have bound : G.edgeCountIn C≤2*p-1 := cost G minimal
  have cross := sum_cap (G.degreeIn C) W 4
    (fun x hx=>attachment G minimal x (outside x hx).1 (outside x hx).2)
  have rem := complete G W
  refine ⟨by omega,?_⟩
  rw [←G.edgeCountIn_perm split,G.edgeCountIn_append,loss,show U.length-(p+1)=W.length by omega]
  omega

theorem minimizer (G : Graph n) (U : List (Fin n)) (P : Path G.Adj (p+1))
    (inside : ∀ i,P.vertex i∈U) :
    ∃ q,∃ Q : Path G.Adj (q+1),Shortest U Q ∧ Q.vertex 0=P.vertex 0 ∧
      Q.vertex (Fin.last q)=P.vertex (Fin.last p) ∧ q%2=p%2 := by
  let goal (k : Nat) := ∃ Q : Path G.Adj (k+1),Q.vertex 0=P.vertex 0 ∧
      Q.vertex (Fin.last k)=P.vertex (Fin.last p) ∧ (∀ i,Q.vertex i∈U) ∧ k%2=p%2
  have found : ∃ k,goal k := ⟨p,P,rfl,rfl,inside,rfl⟩
  obtain ⟨Q,first,last,valid,same⟩ := Nat.find_spec found
  refine ⟨_,Q,⟨valid,?_⟩,first,last,same⟩
  intro k R a b onR eq
  exact Nat.find_min' found ⟨R,a.trans first,b.trans last,onR,eq.trans same⟩

#print axioms exterior
#print axioms minimizer

end Erdos556External.OddEarBudget

namespace Erdos556External.OddEarSaturation

open Erdos556 RamseyC9 Erdos556.OddWindows BipartiteLayerTransport
open ActualBipartiteLayers OddEarRecruit OddParityEar
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {N k t r : Nat} {colour : Erdos556.EdgeColouring N} {sym : ∀ x y,colour x y=colour y x}
  {blue : Fin 3} {sides : Bool → List (Fin N)} {B : Graph r}

def onPool (sides : Bool → List (Fin N)) (u : Fin N) := decide (u∈sides true)

theorem on_side (sides : Bool → List (Fin N)) (u : Fin N) (inside : u∈pool sides) :
    u∈sides (onPool sides u) := by
  by_cases yes : u∈sides true
  · simp [onPool,yes]
  have no := (List.mem_append.mp inside).resolve_right yes
  simpa [onPool,yes] using no

theorem force (sym : ∀ x y,colour x y=colour y x)
    (absent : ¬ MonochromaticCycle k colour) (odd : k%2=1)
    (paths : ExactPaths (fun x y=>colour x y=blue) sides t (k-2))
    (Q : Path (colourGraph colour sym blue).Adj (r+1))
    (inside : ∀ i,Q.vertex i∈exterior sides)
    {a b : Fin N} (aIn : a∈pool sides) (bIn : b∈pool sides) (different : a≠b)
    (left : colour a (Q.vertex 0)=blue) (right : colour (Q.vertex (Fin.last r)) b=blue)
    (wrong : (phase (onPool sides a)+(r+2))%2≠phase (onPool sides b)%2) :
    k<t+(r+2) := by
  by_contra! small
  let p:=k-(r+2)
  have desired : parity (onPool sides b) (onPool sides a) p := by
    unfold p parity
    cases h1 : onPool sides a <;> cases h2 : onPool sides b <;>
      simp [h1,h2,phase] at wrong ⊢ <;> omega
  obtain ⟨P⟩ := paths _ _ b (on_side sides b bIn) a (on_side sides a aIn)
    different.symm p (by unfold p;omega) (by unfold p;omega) desired
  let Q' : Path (fun x y=>colour x y=blue) (r+1) := {
    vertex:=Q.vertex, injective:=Q.injective, step:=fun i=>(Q.step i).2 }
  have split (i j) : P.path.vertex i ≠ Q'.vertex j := by
    intro eq
    have outside := ((DistinctRepresentatives.mem_available (Q.vertex j) (List.finRange N)
      (pool sides)).mp (inside j)).2
    exact outside (eq ▸ P.inside i)
  have exit : colour (P.path.vertex ⟨p+1-1,by omega⟩) (Q'.vertex ⟨0,by omega⟩)=blue := by
    change colour (P.path.vertex (Fin.last p)) (Q.vertex 0)=blue
    rw [show P.path.vertex (Fin.last p)=a from P.ends]
    exact left
  have entrance : colour (Q'.vertex ⟨r+1-1,by omega⟩) (P.path.vertex ⟨0,by omega⟩)=blue := by
    change colour (Q.vertex (Fin.last r)) (P.path.vertex 0)=blue
    rw [show P.path.vertex 0=b from P.starts]
    exact right
  have closed := OddReturn.closePaths colour blue (by omega) (by omega) P.path Q' split exit entrance
  rw [show p+1+(r+1)=k by unfold p;omega] at closed
  exact absent closed

theorem deficit (sym : ∀ x y,colour x y=colour y x)
    (absent : ¬ MonochromaticCycle k colour) (odd : k%2=1)
    (paths : ExactPaths (fun x y=>colour x y=blue) sides t (k-2))
    (independent : ∀ i,∀ x∈sides i,∀ y∈sides i,x≠y→colour x y≠blue)
    (two : B.IsTwoConnected) (notBip : ¬B.Bipartite)
    (embed : Fin r ↪ Fin N) (subgraph : ∀ x y,B.Adj x y→colour (embed x) (embed y)=blue)
    (a b : Fin r) (ha : embed a∈pool sides) (hb : embed b∈pool sides) (ab : a≠b) :
    ∃ p,p<(exterior sides).length ∧ k<t+(p+2) ∧
      (colourGraph colour sym blue).edgeCountIn (exterior sides)≤OddEarBudget.loss (exterior sides).length p := by
  let S := {x | embed x∈pool sides}
  obtain ⟨P,mismatch⟩ := unbalanced (S:=S) two notBip ha hb ab (fun x=>onPool sides (embed x))
  have aIn : embed P.first∈pool sides := P.start
  have bIn : embed P.last∈pool sides := P.finish
  have diff := P.simple 0 _ P.positive (le_refl _)
  have different : embed P.first≠embed P.last := fun e=>diff (embed.injective e)
  have length : 2≤P.len := by
    by_contra! short
    have one : P.len=1 := by have := P.positive;omega
    have edge : colour (embed P.first) (embed P.last)=blue := by
      change colour (embed (P.node 0)) (embed (P.node P.len))=blue
      rw [one]
      exact subgraph _ _ (P.step 0 P.positive)
    have equal : onPool sides (embed P.first)=onPool sides (embed P.last) := by
      rw [one] at mismatch
      cases h1 : onPool sides (embed P.first) <;> cases h2 : onPool sides (embed P.last) <;>
        simp [h1,h2,phase] at *
    have both := on_side sides _ aIn
    rw [equal] at both
    exact independent _ _ both _ (on_side sides _ bIn) different edge
  let p:=P.len-2
  let Q : Path (colourGraph colour sym blue).Adj (p+1) := {
    vertex:=fun i=>embed (P.node (i.val+1))
    injective:=by
      intro i j e
      have same := embed.injective e
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with lt|eq|gt
      · exact False.elim (P.simple _ _ (by omega : i.val+1<j.val+1) (by unfold p at *;omega) same)
      · exact eq
      exact False.elim (P.simple _ _ (by omega : j.val+1< i.val+1) (by unfold p at *;omega) same.symm)
    step:=by
      intro i
      have e := P.step (i.val+1) (by unfold p at *;omega)
      exact ⟨fun eq=>B.loopless _ ((embed.injective eq) ▸ e),subgraph _ _ e⟩ }
  have inside (i) : Q.vertex i∈exterior sides :=
    (DistinctRepresentatives.mem_available _ _ _).mpr
      ⟨List.mem_finRange _,P.outside (i.val+1) (by omega) (by unfold p at *;omega)⟩
  obtain ⟨q,R,low,start,finish,parityR⟩ := OddEarBudget.minimizer _ _ Q inside
  have left : colour (embed P.first) (R.vertex 0)=blue := by
    rw [start]
    exact subgraph _ _ (P.step 0 P.positive)
  have right : colour (R.vertex (Fin.last q)) (embed P.last)=blue := by
    rw [finish]
    change colour (embed (P.node (p+1))) (embed (P.node P.len))=blue
    apply subgraph
    have e := P.step (p+1) (by unfold p;omega)
    rw [show p+1+1=P.len by unfold p;omega] at e
    exact e
  have forced := force sym absent odd paths R low.1 aIn bIn different left right (by
    unfold p at parityR
    omega)
  have costs := OddEarBudget.exterior _ (show (exterior sides).Nodup from
    (List.nodup_finRange _).filter _) low
  exact ⟨q,costs.1,forced,costs.2⟩

#print axioms deficit
end Erdos556External.OddEarSaturation

namespace Erdos556External.C13DoubleLayer
open Erdos556 RamseyC9 BipartiteLayerTransport ActualBipartiteLayers
open SaturatedExterior ExteriorPartitionBudget MultipleLayerBudget
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {colour : Erdos556.EdgeColouring 49} {blue : Fin 3} {k : Nat}

structure Seed (colour : Erdos556.EdgeColouring 49) (blue : Fin 3) (k : Nat) where
  sides : Bool → List (Fin 49)
  once : (pool sides).Nodup
  independent : ∀ i,∀ x∈sides i,∀ y∈sides i,x≠y→colour x y≠blue
  paths : ExactPaths (fun x y=>colour x y=blue) sides k 11

structure Data (colour : Erdos556.EdgeColouring 49) (sym : ∀ x y,colour x y=colour y x) (blue : Fin 3) where
  absent : ¬MonochromaticCycle 13 colour
  stable : ∀ xs : List (Fin 49),xs.Nodup →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y≠blue) → xs.length≤20
  dense : 390≤(colourGraph colour sym blue).edgeCount
  n : Nat
  large : 48≤n
  B : Graph n
  two : B.IsTwoConnected
  nonbip : ¬B.Bipartite
  embed : Fin n ↪ Fin 49
  subgraph : ∀ x y,B.Adj x y→colour (embed x) (embed y)=blue

variable {sym : ∀ x y,colour x y=colour y x}

noncomputable def Seed.order (A : Seed colour blue k) := (pool A.sides).length
noncomputable def Seed.rest (A : Seed colour blue k) := exterior A.sides
noncomputable def Seed.more (A : Seed colour blue k) := additions A.sides colour blue

theorem Seed.upper (A : Seed colour blue k) (D : Data colour sym blue) (small : k≤10) :
    A.order≤37 := by
  exact Nat.le_of_lt_succ (ActualLargeCutExclusion.order_bound (m:=6) (by decide)
    A.sides A.once colour sym blue A.independent A.paths small (by decide) D.absent D.stable)

theorem Seed.apart (A : Seed colour blue k) : ∀ i,∀ x∈A.sides i,∀ y∈A.sides (!i),x≠y := by
  intro i x hx y hy
  cases i
  · exact (List.nodup_append.mp A.once).2.2 x hx y hy
  exact ((List.nodup_append.mp A.once).2.2 y hy x hx).symm

noncomputable def Seed.next (A : Seed colour blue k) (D : Data colour sym blue)
    (small : k≤10) : Seed colour blue (k+2) := by
  have distinct (i : Bool) : (A.sides i).Nodup := by
    cases i
    · exact (List.nodup_append.mp A.once).1
    exact (List.nodup_append.mp A.once).2.1
  have C := clean_actual_layers (m:=6) (by decide) A.sides colour sym blue A.paths
    distinct A.apart A.independent (by decide) D.absent 1 (by omega)
  exact ⟨grown A.sides A.more,List.nodup_append.mpr ⟨C.1 false,C.1 true,C.2.1 false⟩,
    C.2.2.1,C.2.2.2⟩

theorem Seed.size (A : Seed colour blue k) : A.order+A.rest.length=49 := by
  have eq := (exterior_partition A.sides A.once).length_eq
  simpa only [Seed.order,Seed.rest,List.length_append,List.length_finRange] using eq

theorem Seed.step (A : Seed colour blue k) (D : Data colour sym blue) (small : k≤10) :
    (A.next D small).order=A.order+(pool A.more).length := by
  change (pool (grown A.sides A.more)).length=(pool A.sides).length+(pool A.more).length
  simp only [pool,grown,List.length_append]
  omega

theorem Seed.at_least_two (A : Seed colour blue k) (D : Data colour sym blue)
    (enough : 3≤A.order) :
    ∃ a b,D.embed a∈pool A.sides ∧ D.embed b∈pool A.sides ∧ a≠b := by
  classical
  let I := Finset.univ.map D.embed
  let Z := (pool A.sides).toFinset
  have size : Z.card=A.order := List.toFinset_card_of_nodup A.once
  have sz : I.card=D.n := by simp [I]
  have add := Finset.card_union_add_card_inter I Z
  have upper : (I∪Z).card≤49 := by simpa using Finset.card_le_univ (I∪Z)
  have large := D.large
  obtain ⟨x,hx,y,hy,diff⟩ := Finset.one_lt_card.mp (by omega : 1<(I∩Z).card)
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hx).1
  obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hy).1
  exact ⟨a,b,List.mem_toFinset.mp (Finset.mem_inter.mp hx).2,
    List.mem_toFinset.mp (Finset.mem_inter.mp hy).2,fun e=>diff (congrArg D.embed e)⟩

theorem Seed.deficit (A : Seed colour blue k) (D : Data colour sym blue)
    (enough : 3≤A.order) :
    ∃ p,p<A.rest.length ∧ 13<k+(p+2) ∧
      (colourGraph colour sym blue).edgeCountIn A.rest≤OddEarBudget.loss A.rest.length p := by
  obtain ⟨a,b,ha,hb,ab⟩ := A.at_least_two D enough
  exact OddEarSaturation.deficit sym D.absent (by decide) A.paths A.independent D.two D.nonbip
    D.embed D.subgraph a b ha hb ab

theorem cut_bound (A : Bool → List (Fin 49))
    (free : ∀ i,∀ x∈A i,∀ y∈A i,x≠y→colour x y≠blue)
    (sym : ∀ x y,colour x y=colour y x) :
    (colourGraph colour sym blue).edgeCountIn (pool A)≤(pool A).length*(pool A).length/4 := by
  have cap := CutEdgeBudget.cut_edges_le (colourGraph colour sym blue) (A false) (A true)
    (fun x hx y hy e=>free false x hx y hy e.1 e.2)
    (fun x hx y hy e=>free true x hx y hy e.1 e.2)
  unfold pool
  rw [List.length_append]
  exact cap.trans (BalancedCutProduct.product_cap _ _)

theorem Seed.permute (A : Seed colour blue k) (D : Data colour sym blue) (small : k≤10) :
    (pool (A.next D small).sides).Perm (pool A.more++pool A.sides) := by
  change ((A.sides false++A.more false)++(A.sides true++A.more true)).Perm
    ((A.more false++A.more true)++(A.sides false++A.sides true))
  have switch (x y z : List (Fin 49)) : (x++(y++z)).Perm (y++(x++z)) :=
    by simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=x) (l₂:=y)).append_right z
  simp only [List.append_assoc]
  refine (switch _ _ _).trans (List.Perm.append_left _ ?_)
  exact ((List.perm_append_comm (l₁:=A.sides false) (l₂:=A.sides true++A.more true))).trans
    (by rw [List.append_assoc]; exact (switch _ _ _).trans (List.Perm.append_left _ List.perm_append_comm))

theorem Seed.off (A : Seed colour blue k) (x) (hx : x∈A.rest) : x∉pool A.sides :=
  ((DistinctRepresentatives.mem_available x (List.finRange 49) _).mp hx).2

theorem Seed.simple (A : Seed colour blue k) (D : Data colour sym blue) (small : k≤10)
    (x) (hx : x∈(A.next D small).rest) :
    (colourGraph colour sym blue).degreeIn (pool A.sides) x≤1 := by
  have absent := (A.next D small).off x hx
  have outside : x∉pool A.sides := fun mem=>absent
    ((A.permute D small).mem_iff.mpr (List.mem_append_right _ mem))
  apply CutEdgeBudget.simple_degree_le_one _ _ A.once
  intro a ha b hb e1 e2
  by_contra diff
  have no (i) (a1 : a∈A.sides i) (b1 : b∈A.sides i) : False := by
    have member : x∈A.more (!i) := (additions_exhaustive _ _ _ _ _).mpr
      ⟨outside,by rw [Bool.not_not];exact ⟨a,a1,b,b1,diff,e1.2,e2.2⟩⟩
    have found : x∈pool A.more := by
      cases i
      · exact List.mem_append_right _ member
      exact List.mem_append_left _ member
    exact absent ((A.permute D small).mem_iff.mpr (List.mem_append_left _ found))
  have cross := BipartiteLayerCleaning.no_opposite_touches (m:=6) (by decide) A.sides A.apart
    colour sym blue A.paths (by omega) (by decide) D.absent x outside
  rcases List.mem_append.mp ha with ha|ha <;> rcases List.mem_append.mp hb with hb|hb
  · exact no false ha hb
  · exact cross false a ha b hb e1.2 e2.2
  · exact cross true a ha b hb e1.2 e2.2
  exact no true ha hb

theorem Seed.more_part (A : Seed colour blue k) (D : Data colour sym blue) (small : k≤10) :
    ((pool A.more)++(A.next D small).rest).Perm A.rest := by
  let B := A.next D small
  have split := exterior_partition B.sides B.once
  have swapped : (pool B.sides).Perm (pool A.sides++pool A.more) :=
    (A.permute D small).trans List.perm_append_comm
  have same := ((swapped.symm.append_right B.rest).trans split).trans
    (exterior_partition A.sides A.once).symm
  rw [List.append_assoc] at same
  exact (List.perm_append_left_iff _).mp same

theorem Seed.outside_cap (A : Seed colour blue k) (D : Data colour sym blue) (small : k≤10)
    (d : Nat) (high : ∀ x∈A.rest,(colourGraph colour sym blue).degreeIn (pool A.sides) x≤d+1) :
    (colourGraph colour sym blue).edgeCount ≤
      (colourGraph colour sym blue).edgeCountIn (pool A.sides) +
      A.rest.length+d*(pool A.more).length+
      (colourGraph colour sym blue).edgeCountIn A.rest := by
  let B:=A.next D small
  let H:=colourGraph colour sym blue
  have split := A.more_part D small
  have ext (x) (hx : x∈pool A.more) : x∈A.rest :=
    split.mem_iff.mp (List.mem_append_left _ hx)
  have total := (split.map (H.degreeIn (pool A.sides))).sum_eq
  rw [List.map_append,List.sum_append] at total
  have rows := OddEarBudget.sum_cap (H.degreeIn (pool A.sides)) (pool A.more) (d+1)
    (fun x hx=>high x (ext x hx))
  rw [Nat.add_mul,Nat.one_mul] at rows
  have others := OddEarBudget.sum_cap (H.degreeIn (pool A.sides)) B.rest 1
    (fun x hx=>A.simple D small x hx)
  have count := H.edgeCountIn_perm (exterior_partition A.sides A.once)
  rw [H.edgeCountIn_finRange,H.edgeCountIn_append,CutEdgeBudget.cross_symmetric] at count
  have lengths:=split.length_eq
  rw [List.length_append] at lengths
  change H.edgeCount≤H.edgeCountIn (pool A.sides)+A.rest.length+d*(pool A.more).length+
    H.edgeCountIn A.rest
  change H.edgeCountIn (pool A.sides)+H.edgeCountIn A.rest+
    (A.rest.map (H.degreeIn (pool A.sides))).sum=H.edgeCount at count
  unfold B at others
  omega


theorem Seed.intermediate (A : Seed colour blue k) (D : Data colour sym blue) (small : k≤10)
    (high : ∀ x∈A.rest,(colourGraph colour sym blue).degreeIn (pool A.sides) x≤10) :
    let B := A.next D small
    let q := (pool A.more).length
    (colourGraph colour sym blue).edgeCountIn (pool B.sides) ≤
      A.order*A.order/4+q*q/4+10*q ∧
    ∀ x∈B.rest,(colourGraph colour sym blue).degreeIn (pool B.sides) x≤q+1 := by
  let B:=A.next D small
  let H:=colourGraph colour sym blue
  have inc (i) (x) (hx : x∈A.more i) : x∈B.sides i := List.mem_append_right _ hx
  have fresh (x) (hx : x∈pool A.more) : x∈A.rest :=
    (A.more_part D small).mem_iff.mp (List.mem_append_left _ hx)
  have rows := OddEarBudget.sum_cap (H.degreeIn (pool A.sides)) (pool A.more) 10
    (fun x hx=>high x (fresh _ hx))
  have old : H.edgeCountIn (pool A.sides) ≤ A.order*A.order/4 := cut_bound _ A.independent sym
  have extra := cut_bound (blue:=blue) A.more
    (fun i x hx y hy=>B.independent i x (inc i x hx) y (inc i y hy)) sym
  constructor
  · rw [H.edgeCountIn_perm (A.permute D small),H.edgeCountIn_append]
    unfold H at *
    omega
  intro x hx
  have low := A.simple D small x hx
  have few : H.degreeIn (pool A.more) x≤(pool A.more).length := List.countP_le_length
  have rewrite : H.degreeIn (pool B.sides) x =
      H.degreeIn (pool A.more) x+H.degreeIn (pool A.sides) x := by
    unfold Graph.degreeIn
    rw [←List.countP_append]
    exact (A.permute D small).countP_eq _
  exact rewrite.trans_le (Nat.add_le_add few low)

def extCap (k r : Nat) : Nat :=
  if r≤24 then min (OddEarBudget.loss r (12-k)) (66+Nat.choose (r-12+1) 2)
  else OddEarBudget.loss r (12-k)

theorem Seed.bound (A : Seed colour blue k) (D : Data colour sym blue)
    (enough : 24≤A.order) (stage : k=4 ∨ k=6) :
    (colourGraph colour sym blue).edgeCountIn A.rest≤extCap k (49-A.order) := by
  have check : ∀ k : Fin 7,∀ r : Fin 26,∀ p : Fin 25,(k.val=4 ∨ k.val=6) →
      p.val<r.val → 13<k.val+(p.val+2) →
      OddEarBudget.loss r.val p.val≤OddEarBudget.loss r.val (12-k.val) := by
    decide +kernel
  obtain ⟨p,a,b,c⟩ := A.deficit D (by omega)
  have length:=A.size
  have total:=A.upper D (by omega)
  have cap := c.trans (check ⟨k,by omega⟩ ⟨A.rest.length,by omega⟩ ⟨p,by omega⟩ stage a b)
  rw [show 49-A.order=A.rest.length by omega,extCap]
  split_ifs with h
  · apply le_min cap
    exact ExteriorStrictQuarter.source_exterior_bound (m:=6) (by decide) A.rest
      ((List.nodup_finRange _).filter _) (by omega) h colour sym blue D.absent
  exact cap

def fee (s q : Nat) :=
  min (s*s/4+(49-s)+9*q+extCap 4 (49-s))
    (s*s/4+q*q/4+10*q+(49-(s+q))+q*(37-(s+q))+extCap 6 (49-(s+q)))

theorem numerical : ∀ s : Fin 38,∀ q : Fin 14,24≤s.val → s.val+q.val≤37 →
    fee s.val q.val≤385 := by decide +kernel

theorem impossible (A : Seed colour blue 4) (D : Data colour sym blue)
    (large : 24≤A.order)
    (high : ∀ x∈A.rest,(colourGraph colour sym blue).degreeIn (pool A.sides) x≤10) : False := by
  let H:=colourGraph colour sym blue
  let B:=A.next D (by decide)
  let q:=(pool A.more).length
  let u:=(pool B.more).length
  have step : B.order=A.order+q := A.step D _
  have step' : (B.next D (by decide)).order=B.order+u := B.step D _
  have top : B.order≤37 := B.upper D (by decide)
  have top' := (B.next D (by decide)).upper D (by decide)
  have limit := numerical ⟨A.order,by omega⟩ ⟨q,by omega⟩ large (show A.order+q≤37 by omega)
  have left := A.outside_cap D (by decide) 9 high
  have start : H.edgeCountIn (pool A.sides)≤A.order*A.order/4 := cut_bound _ A.independent sym
  have ra := A.bound D large (Or.inl rfl)
  have rb := B.bound D (by omega) (Or.inr rfl)
  change H.edgeCountIn B.rest≤extCap 6 (49-B.order) at rb
  have inner := A.intermediate D (by decide) high
  have right := B.outside_cap D (by decide) q inner.2
  have Bcost : H.edgeCountIn (pool B.sides)≤A.order*A.order/4+q*q/4+10*q := inner.1
  have product : q*u≤q*(37-B.order) := Nat.mul_le_mul_left _ (by omega)
  have budget : H.edgeCount≤fee A.order q := by
    have a:=A.size
    have b:=B.size
    unfold fee
    rw [←step]
    apply le_min
    · unfold q H at *;omega
    change H.edgeCount≤H.edgeCountIn (pool B.sides)+B.rest.length+q*u+
      H.edgeCountIn B.rest at right
    unfold H at *
    omega
  exact (show ¬390≤385 by decide) (D.dense.trans (budget.trans limit))

#print axioms impossible
end Erdos556External.C13DoubleLayer

namespace Erdos556External.C13StrongSeed
open Erdos556 RamseyC9 BipartiteLayerTransport ActualBipartiteLayers
open LayerRoutes C13DoubleLayer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {colour : Erdos556.EdgeColouring 49} {blue : Fin 3}
  {sym : ∀ x y,colour x y=colour y x}

def Supply (colour : Erdos556.EdgeColouring 49) (blue : Fin 3) (x : Fin 49)
    (L : List (Fin 49)) (d : Nat) : Prop :=
  ∃ F : Finset (Fin 49),d≤F.card ∧ ∀ y∈F,y∈L ∧ colour x y=blue

def Strong (A : Seed colour blue 4) : Prop :=
  ∀ i,∀ x∈A.sides i,Supply colour blue x (A.sides (!i)) 10

theorem mem (A : Seed colour blue 4) {i x} (hx : x∈A.sides i) : x∈pool A.sides := by
  cases i
  · exact List.mem_append_left _ hx
  exact List.mem_append_right _ hx

theorem size_le (A : Seed colour blue 4) (D : Data colour sym blue) (i) :
    (A.sides i).toFinset.card≤20 := by
  have once : (A.sides i).Nodup := by
    cases i
    · exact (List.nodup_append.mp A.once).1
    exact (List.nodup_append.mp A.once).2.1
  exact (List.toFinset_card_le _).trans (D.stable _ once (A.independent i))

theorem square (A : Seed colour blue 4) (D : Data colour sym blue) (stock : Strong A)
    (i x) (hx : x∈A.sides i) :
    ∃ u∈A.sides i,u≠x ∧ ∃ a∈A.sides (!i),∃ b∈A.sides (!i),a≠b ∧
      colour x a=blue ∧ colour u a=blue ∧ colour x b=blue ∧ colour u b=blue := by
  classical
  obtain ⟨T,big,edges⟩ := stock i x hx
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (by omega : 1<T.card)
  have room : (T.erase a).erase b |>.Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ab.symm,hb⟩),Finset.card_erase_of_mem ha]
    omega
  obtain ⟨c,hc'⟩ := room
  obtain ⟨cb,hc''⟩ := Finset.mem_erase.mp hc'
  obtain ⟨ca,hc⟩ := Finset.mem_erase.mp hc''
  have grow (a) (ha : a∈T) :
      ∃ F : Finset (Fin 49),9≤F.card ∧ F⊆(A.sides i).toFinset ∧
        ∀ z∈F,z≠x ∧ colour z a=blue := by
    obtain ⟨F,sz,links⟩ := stock _ _ (edges a ha).1
    rw [Bool.not_not] at links
    refine ⟨F.erase x,?_,?_,?_⟩
    · by_cases found : x∈F
      · rw [Finset.card_erase_of_mem found];omega
      rw [Finset.erase_eq_of_notMem found];omega
    · exact fun z hz=>List.mem_toFinset.mpr (links z (Finset.mem_erase.mp hz).2).1
    exact fun z hz=>⟨(Finset.mem_erase.mp hz).1,(sym _ _).trans (links z (Finset.mem_erase.mp hz).2).2⟩
  obtain ⟨X,xsz,xin,xx⟩ := grow a ha
  obtain ⟨Y,ysz,yin,yy⟩ := grow b hb
  obtain ⟨Z,zsz,zin,zz⟩ := grow c hc
  by_contra! ruled
  have no {a b} {M N : Finset (Fin 49)} (ha : a∈T) (hb : b∈T) (diff : a≠b)
      (subset : M⊆(A.sides i).toFinset)
      (f : ∀ z∈M,z≠x ∧ colour z a=blue) (g : ∀ z∈N,z≠x ∧ colour z b=blue) : Disjoint M N := by
    apply Finset.disjoint_left.mpr
    intro z zm zn
    exact ruled z (List.mem_toFinset.mp (subset zm)) (f _ zm).1
      a (edges _ ha).1 b (edges _ hb).1 diff (edges _ ha).2 (f _ zm).2 (edges _ hb).2 (g _ zn).2
  have xy := no ha hb ab xin xx yy
  have xz := no ha hc ca.symm xin xx zz
  have yz := no hb hc cb.symm yin yy zz
  have enough := (Finset.card_le_card (Finset.union_subset (Finset.union_subset xin yin) zin)).trans
    (size_le A D i)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨xz,yz⟩),
    Finset.card_union_of_disjoint xy] at enough
  omega

theorem chain4 {w x y z v : Fin 49}
    (xy : colour x y=blue) (yz : colour y z=blue) (zv : colour z v=blue)
    (vw : colour v w=blue) (nodup : [x,y,z,v,w].Nodup) :
    Nonempty (Route (fun i j=>colour i j=blue) [x,y,z,v,w] 4 x w) := by
  let tail : Route (fun i j=>colour i j=blue) [w] 0 w w := {
    path:={ vertex:=fun _=>w,injective:=fun i j _=>Fin.ext (by have := i.isLt;have := j.isLt;omega), step:=by intro i;have := i.isLt; omega }
    starts:=rfl,ends:=rfl,inside:=fun _=>List.mem_singleton_self _ }
  simp only [List.nodup_cons] at nodup
  exact ⟨((((tail.prepend v nodup.2.2.2.1 vw).prepend z nodup.2.2.1 zv).prepend y
    nodup.2.1 yz).prepend x nodup.1 xy)⟩

theorem four (A : Seed colour blue 4) (D : Data colour sym blue) (stock : Strong A)
    (i x) (hx : x∈A.sides i) (w) (outside : w∉pool A.sides)
    (many : Supply colour blue w (A.sides (!i)) 11) :
    Nonempty (Route (fun i j=>colour i j=blue) (w::pool A.sides) 4 w x) := by
  obtain ⟨u,hu,ne,a,ha,b,hb,diff,xa,ua,xb,ub⟩ := square A D stock i x hx
  obtain ⟨F,fs,f⟩ := stock i u hu
  obtain ⟨W,ws,g⟩ := many
  have cap : (F∪W).card≤20 := (Finset.card_le_card (show F∪W ⊆ (A.sides (!i)).toFinset by
    intro z hz
    apply List.mem_toFinset.mpr
    exact (Finset.mem_union.mp hz).elim (fun h=>(f _ h).1) (fun h=>(g _ h).1))).trans (size_le A D _)
  have eq := Finset.card_union_add_card_inter F W
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0<(F∩W).card)
  obtain ⟨vin,uv⟩ := f v (Finset.mem_inter.mp hv).1
  have wv := (g v (Finset.mem_inter.mp hv).2).2
  obtain ⟨z,zin,vz,uz,xz⟩ : ∃ z∈A.sides (!i),v≠z ∧ colour u z=blue ∧ colour x z=blue := by
    by_cases e : v=a
    · exact ⟨b,hb,e.symm ▸ diff,ub,xb⟩
    exact ⟨a,ha,e,ua,xa⟩
  have apart (x) (hx : x∈pool A.sides) : w≠x := fun e=>outside (e.symm ▸ hx)
  have nd : [w,v,u,z,x].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
    exact ⟨⟨apart _ (mem A vin),apart _ (mem A hu),apart _ (mem A zin),apart _ (mem A hx)⟩,
      ⟨(A.apart i _ hu _ vin).symm,vz,(A.apart i _ hx _ vin).symm⟩,
      ⟨A.apart i _ hu _ zin,ne⟩,⟨(A.apart i _ hx _ zin).symm,id⟩⟩
  obtain ⟨P⟩ := chain4 wv ((sym _ _).trans uv) uz ((sym _ _).trans xz) nd
  refine ⟨P.widen ?_⟩
  intro v' him
  simp only [List.mem_cons,List.not_mem_nil,or_false] at him
  rcases him with rfl|rfl|rfl|rfl|rfl
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (mem A vin)
  · exact List.mem_cons_of_mem _ (mem A hu)
  · exact List.mem_cons_of_mem _ (mem A zin)
  exact List.mem_cons_of_mem _ (mem A hx)

theorem entrance (A : Seed colour blue 4) (D : Data colour sym blue) (stock : Strong A)
    (i w) (outside : w∉pool A.sides) (many : Supply colour blue w (A.sides (!i)) 11)
    (j x) (hx : x∈A.sides j) (k : Nat) (low : 4≤k) (high : k≤11) (p : parity i j k) :
    Nonempty (Route (fun i j=>colour i j=blue) (w::pool A.sides) k w x) := by
  by_cases eq : k=4
  · subst k
    have same : i=j := by
      by_contra ne
      rw [parity,ite_eq_right ne] at p;omega
    subst j
    exact four A D stock i x hx w outside many
  obtain ⟨F,sz,f⟩ := many
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (show 1<F.card by omega)
  obtain ⟨v,hv,vx⟩ : ∃ v∈F,v≠x := by
    by_cases same : a=x
    · exact ⟨b,hb,same ▸ ab.symm⟩
    exact ⟨a,ha,same⟩
  have par : parity (!i) j (k-1) := by
    cases i <;> cases j <;> simp [parity] at * <;> omega
  obtain ⟨R⟩ := A.paths (!i) j v (f v hv).1 x hx vx (k-1) (by omega) (by omega) par
  have grown := R.prepend w outside (f v hv).2
  rw [show k-1+1=k by omega] at grown
  exact ⟨grown⟩

theorem backwards {x y : Fin 49} {L : List (Fin 49)} {k : Nat}
    (sym : ∀ x y,colour x y=colour y x)
    (P : Route (fun i j=>colour i j=blue) L k x y) :
    Nonempty (Route (fun i j=>colour i j=blue) L k y x) := by
  obtain ⟨Q,a,b,all⟩ := JoinAtPathEndpoint.reverse (fun x y e=>(sym y x).trans e) P.path
  refine ⟨⟨Q,a.trans P.ends,b.trans P.starts,?_⟩⟩
  intro i
  obtain ⟨j,e⟩:=all i
  rw [e]
  exact P.inside j

theorem extend (A : Seed colour blue 4) (D : Data colour sym blue) (stock : Strong A)
    (i w) (outside : w∉pool A.sides) (many : Supply colour blue w (A.sides (!i)) 11)
    (free : ∀ y∈A.sides i,colour w y≠blue) :
    ∃ B : Seed colour blue 4,Strong B ∧ A.order<B.order := by
  classical
  let L := fun j=> if j=i then w::A.sides j else A.sides j
  have kept (j) : A.sides j⊆L j := by
    intro y hy
    unfold L;split
    · exact List.mem_cons_of_mem _ hy
    exact hy
  have exactMem (j) (y) (hy : y∈L j) : (j=i ∧ y=w) ∨ y∈A.sides j := by
    by_cases same : j=i
    · simp only [L,ite_eq_left same,List.mem_cons] at hy
      exact hy.imp_left (fun e=>⟨same,e⟩)
    exact Or.inr (by simpa [L,same] using hy)
  have order : (pool L).Perm (w::pool A.sides) := by
    cases i
    · simp only [pool,L,Bool.true_eq_false,ite_true,ite_false,List.cons_append]
      exact List.Perm.refl _
    · simpa [pool,L] using (List.perm_middle (l₁:=A.sides false) (l₂:=A.sides true) (a:=w))
  have wide : w::pool A.sides⊆pool L := fun _ hx=>order.mem_iff.mpr hx
  have old : pool A.sides⊆pool L := fun _ hx=>wide (List.mem_cons_of_mem _ hx)
  have ind (j) (x) (hx : x∈L j) (y) (hy : y∈L j) (d : x≠y) : colour x y≠blue := by
    rcases exactMem j x hx with ⟨e,rfl⟩|x0
    · rcases exactMem j y hy with ⟨_,rfl⟩|y0
      · exact False.elim (d rfl)
      exact free _ (e ▸ y0)
    rcases exactMem j y hy with ⟨e,rfl⟩|y0
    · exact fun bad=>free x (e ▸ x0) ((sym _ x).trans bad)
    exact A.independent j x x0 y y0 d
  have paths : ExactPaths (fun x y=>colour x y=blue) L 4 11 := by
    intro j h x hx y hy diff k low high par
    rcases exactMem j x hx with ⟨rfl,rfl⟩|x0
    · rcases exactMem h y hy with ⟨_,rfl⟩|y0
      · exact False.elim (diff rfl)
      obtain ⟨P⟩ := entrance A D stock _ _ outside many h y y0 k low high par
      exact ⟨P.widen wide⟩
    rcases exactMem h y hy with ⟨rfl,rfl⟩|y0
    · have flip : parity h j k := by cases h <;> cases j <;> simpa [parity] using par
      obtain ⟨P⟩ := entrance A D stock _ _ outside many j x x0 k low high flip
      exact backwards sym (P.widen wide)
    obtain ⟨P⟩:=A.paths j h x x0 y y0 diff k low high par
    exact ⟨P.widen old⟩
  let B : Seed colour blue 4 := ⟨L,order.nodup_iff.mpr (List.nodup_cons.mpr ⟨outside,A.once⟩),ind,paths⟩
  refine ⟨B,?_,?_⟩
  · intro j x hx
    have fan : Supply colour blue x (A.sides (!j)) 10 := by
      rcases exactMem j x hx with ⟨e,rfl⟩|x0
      · subst j;obtain ⟨F,sz,f⟩:=many;exact ⟨F,by omega,f⟩
      exact stock _ _ x0
    obtain ⟨F,sz,f⟩:=fan
    exact ⟨F,sz,fun v hv=>⟨kept _ (f v hv).1,(f v hv).2⟩⟩
  change (pool A.sides).length<(pool L).length
  rw [order.length_eq,List.length_cons]
  omega

theorem extend_rich (A : Seed colour blue 4) (D : Data colour sym blue) (stock : Strong A)
    (w) (fresh : w∈A.rest) (rich : 10<(colourGraph colour sym blue).degreeIn (pool A.sides) w) :
    ∃ B : Seed colour blue 4,Strong B ∧ A.order<B.order := by
  classical
  let G := colourGraph colour sym blue
  let F := ((pool A.sides).filter (fun x=>decide (G.Adj w x))).toFinset
  have size : 11≤F.card := by
    rw [show F.card=_ from List.toFinset_card_of_nodup (A.once.filter (fun x=>decide (G.Adj w x)))]
    rw [←List.countP_eq_length_filter]
    exact rich
  have hits (x) (hx : x∈F) : x∈pool A.sides ∧ colour w x=blue := by
    have e := List.mem_filter.mp (List.mem_toFinset.mp hx)
    exact ⟨e.1,(of_decide_eq_true e.2).2⟩
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0<F.card)
  obtain ⟨i,hi⟩ : ∃ i,z∈A.sides i := by
    rcases List.mem_append.mp (hits z hz).1 with l|r
    · exact ⟨false,l⟩
    exact ⟨true,r⟩
  have no (x) (hx : x∈A.sides (!i)) : colour w x≠blue :=
    BipartiteLayerCleaning.no_opposite_touches (m:=6) (by decide) A.sides A.apart
      colour sym blue A.paths (by decide) (by decide) D.absent w (A.off w fresh)
      i z hi x hx (hits _ hz).2
  apply extend A D stock (!i) w (A.off w fresh) _ no
  rw [Bool.not_not]
  refine ⟨F,size,?_⟩
  intro x hx
  obtain ⟨atX,hit⟩:=hits x hx
  have cannot : x∉A.sides (!i) := fun mem=>no _ mem hit
  refine ⟨?_,hit⟩
  cases i
  · exact (List.mem_append.mp atX).resolve_right cannot
  exact (List.mem_append.mp atX).resolve_left cannot

theorem excludes (A : Seed colour blue 4) (D : Data colour sym blue)
    (stock : Strong A) (large : 24≤A.order) : False := by
  classical
  let P (n : Nat) := ∃ B : Seed colour blue 4,Strong B ∧ B.order=n
  let m:=Nat.findGreatest P 37
  obtain ⟨B,ready,size⟩ := Nat.findGreatest_spec (P:=P) (m:=A.order) (n:=37)
    (A.upper D (by decide)) ⟨A,stock,rfl⟩
  change B.order=m at size
  have best (C : Seed colour blue 4) (valid : Strong C) : C.order≤m :=
    Nat.le_findGreatest (P:=P) (C.upper D (by decide)) ⟨C,valid,rfl⟩
  have low:=best A stock
  apply C13DoubleLayer.impossible B D (by omega)
  intro w hw
  by_contra! high
  obtain ⟨C,ok,more⟩:=extend_rich B D ready _ hw high
  have own:=best C ok
  omega

#print axioms excludes
end Erdos556External.C13StrongSeed
