module
import all Erdos556External.ActualFamilyEdgeCount
import all Erdos556External.LayerRoutes

/-! Christian Hissibini, private. An edge bound for a shortest simple path
of a prescribed parity in an arbitrary set of vertices. -/
namespace Erdos556External.OddParityEar
open RamseyC9 Erdos556.OddWindows
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
universe u

variable {V : Type u} {R : V → V → Prop} {p : Nat}

/-- Minimal among paths with the same ends in the given pool and the same parity. -/
def Shortest (U : List V) (P : Path R (p+1)) : Prop :=
  (∀ i,P.vertex i∈U) ∧
  ∀ (k : Nat) (Q : Path R (k+1)),Q.vertex 0=P.vertex 0 →
    Q.vertex (Fin.last k)=P.vertex (Fin.last p) → (∀ i,Q.vertex i∈U) →
    k%2=p%2 → p≤k

variable {U : List V} {P : Path R (p+1)}

def atN (P : Path R (p+1)) (i : Nat) := P.vertex ⟨min i p,by omega⟩

theorem atN_val (i : Fin (p+1)) : atN P i.val=P.vertex i := by
  apply congrArg P.vertex
  exact Fin.ext (by simp only [Nat.min_eq_left (by omega : i.val≤p)])

private theorem atN_inj {i j : Nat} (a : i≤p) (b : j≤p) (h : atN P i=atN P j) :
    i=j := by
  have e := congrArg Fin.val (P.injective h)
  simpa only [min_eq_left a,min_eq_left b] using e

private theorem next {i j : Nat} (h : i+1=j) (b : j≤p) : R (atN P i) (atN P j) := by
  subst j
  have s := P.step ⟨i,by omega⟩
  simpa only [atN,Nat.min_eq_left (by omega : i≤p),Nat.min_eq_left b] using s

private theorem smaller (h : Shortest U P) (q : Nat) (f : Nat → V)
    (short : q<p) (same : q%2=p%2) (first : f 0=atN P 0) (last : f q=atN P p)
    (inside : ∀ t,t≤q → f t∈U)
    (inj : ∀ i j,i<j → j≤q → f i≠f j)
    (link : ∀ t,t<q → R (f t) (f (t+1))) : False := by
  let Q : Path R (q+1) := {
    vertex := fun i=>f i.val
    injective := by
      intro i j ij
      rcases lt_trichotomy i.val j.val with lt|eq|gt
      · exact False.elim (inj i.val j.val lt (by omega) ij)
      · exact Fin.ext eq
      exact False.elim (inj j.val i.val gt (by omega) ij.symm)
    step := fun i=>link i.val i.isLt }
  have lower := h.2 q Q (first.trans (atN_val 0)) (last.trans (atN_val (Fin.last p)))
    (fun i=>inside i.val (by omega)) same
  omega

theorem even_chord (h : Shortest U P) {i d : Nat} (gap : 2≤d) (fits : i+d≤p)
    (chord : R (atN P i) (atN P (i+d))) : d%2=0 := by
  by_contra odd
  let f := fun t : Nat=>if t≤ i then t else t+d-1
  have fits' (t) (le : t≤p+1-d) : f t≤p := by unfold f;split<;>omega
  apply smaller h (p+1-d) (fun t=>atN P (f t)) (by omega) (by omega)
  · simp [f]
  · exact congrArg (atN P) (by unfold f;split<;>omega)
  · exact fun t _=>h.1 _
  · intro a b lt le eq
    have e := atN_inj (fits' a (by omega)) (fits' b le) eq
    unfold f at e
    split_ifs at e <;> omega
  intro t lt
  by_cases atI : t=i
  · subst t
    simpa [f,show ¬i+1≤ i by omega,show i+1+d-1=i+d by omega] using chord
  apply next _ (fits' (t+1) (by omega))
  unfold f
  split_ifs <;> omega

theorem chords_close (sym : ∀ x y,R x y → R y x) (h : Shortest U P)
    {i j d : Nat} (gap : 2≤d) (_later : i≤j) (fits : j+d≤p)
    (left : R (atN P i) (atN P (i+d))) (right : R (atN P j) (atN P (j+d))) :
    j≤ i+1 := by
  by_contra far
  let m := (i+d-j)+(j-(i+d))
  let b := i+1+m
  let q := b+1+(p-(j+d))
  have forward : i+d≤j → b+d-1=j := by unfold b m;omega
  have reverse : j≤ i+d → i+d-(b-(i+1))=j := by unfold b m;omega
  have len : q<p ∧ q%2=p%2 := by unfold q b m;omega
  let f := fun t : Nat=>if t≤ i then t else if t≤b then
    (if i+d≤j then t+d-1 else i+d-(t-(i+1))) else j+d+(t-(b+1))
  have mid : b≥i+1 := by unfold b; omega
  have fits' (t) (le : t≤q) : f t≤p := by
    unfold f
    split_ifs <;> unfold q b m at * <;> omega
  apply smaller h q (fun t=>atN P (f t)) len.1 len.2
  · simp [f]
  · exact congrArg (atN P) (by unfold f;split_ifs<;>unfold q at *<;>omega)
  · exact fun t _=>h.1 _
  · intro a c lt le eq
    have e := atN_inj (fits' a (by omega)) (fits' c le) eq
    unfold f at e
    split_ifs at e <;> unfold q b m at * <;> omega
  intro t lt
  by_cases atI : t=i
  · subst t
    rw [show f i=i by simp [f],show f (i+1)=i+d by unfold f;split_ifs<;>omega]
    exact left
  by_cases atB : t=b
  · subst t
    rw [show f b=j by unfold f;split_ifs<;>omega,
      show f (b+1)=j+d by unfold f;split_ifs<;>omega]
    exact right
  have dir : f t+1=f (t+1) ∨ f (t+1)+1=f t := by
    unfold f;split_ifs<;>unfold q b m at *<;>omega
  rcases dir with inc|dec
  · exact next inc (fits' _ (by omega))
  exact sym _ _ (next dec (fits' _ (by omega)))

theorem contact_gap (sym : ∀ x y,R x y → R y x) (h : Shortest U P)
    (z : V) (mem : z∈U) (fresh : ∀ a,P.vertex a≠z)
    {i j : Nat} (_later : i≤j) (fits : j≤p)
    (left : R z (atN P i)) (right : R z (atN P j)) (same : i%2=j%2) :
    j≤ i+2 := by
  by_contra far
  let q := i+2+(p-j)
  let f := fun t : Nat=>if t≤ i then atN P t else if t=i+1 then z else atN P (t+j-(i+2))
  apply smaller h q f (by unfold q;omega) (by unfold q;omega)
  · simp [f]
  · unfold f
    rw [ite_eq_right (by unfold q;omega),ite_eq_right (by unfold q;omega),show q+j-(i+2)=p by unfold q;omega]
  · intro t le
    unfold f;split_ifs <;> first|exact h.1 _|exact mem
  · intro a b lt le eq
    unfold q at le
    unfold f at eq
    split_ifs at eq <;> first|omega|exact fresh _ eq|exact fresh _ eq.symm|
      have e := atN_inj (by omega) (by omega) eq;omega
  intro t lt
  unfold q at lt
  by_cases atI : t=i
  · subst t
    rw [show f i=atN P i by simp [f],show f (i+1)=z by simp [f]]
    exact sym _ _ left
  by_cases atB : t=i+1
  · subst t
    rw [show f (i+1)=z by simp [f],show f (i+1+1)=atN P j by
      unfold f;rw [ite_eq_right (by omega),ite_eq_right (by omega),show i+1+1+j-(i+2)=j by omega]]
    exact right
  unfold f;split_ifs <;> first|omega|exact next (by omega) (by omega)

variable {n : Nat}

def labels (P : Path R (p+1)) := (List.finRange (p+1)).map P.vertex

private theorem row (G : Graph n) (Q : Path G.Adj (p+1)) (z : Fin n) :
    G.degreeIn (labels Q) z=Fintype.card {i : Fin (p+1) // G.Adj z (Q.vertex i)} := by
  classical
  rw [Graph.degreeIn,labels,List.countP_map,List.countP_eq_length_filter,
    ←List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),Fintype.card_subtype]
  congr 1
  ext i
  simp

theorem attachment (G : Graph n) {U : List (Fin n)} {Q : Path G.Adj (p+1)}
    (h : Shortest U Q) (z : Fin n) (mem : z∈U) (fresh : z∉labels Q) :
    G.degreeIn (labels Q) z≤4 := by
  rw [row]
  let points := {i : Fin (p+1) // G.Adj z (Q.vertex i)}
  have bound (i j : points) (le : i.val.val≤j.val.val) (same : i.val.val%2=j.val.val%2) :
      j.val.val≤ i.val.val+2 := by
    refine contact_gap (fun _ _ e=>G.symmetric e) h z mem
      (fun a e=>fresh (List.mem_map.mpr ⟨a,List.mem_finRange _,e⟩)) le (by omega) ?_ ?_ same
    · rw [atN_val];exact i.property
    · rw [atN_val];exact j.property
  let f : points→Fin 4 := fun i=>⟨i.val.val%4,by omega⟩
  have inj : Function.Injective f := by
    intro i j eq
    have e : i.val.val%4=j.val.val%4 := congrArg Fin.val eq
    apply Subtype.ext;apply Fin.ext
    rcases le_total i.val.val j.val.val with le|ge
    · have := bound i j le (by omega)
      omega
    · have := bound j i ge (by omega)
      omega
  simpa using Fintype.card_le_of_injective f inj

private def slot (p i j : Nat) :=
  if j=i+1 then i else p+(j-i-2)+(i%2)

private theorem position (G : Graph n) {U : List (Fin n)} {Q : Path G.Adj (p+1)}
    (h : Shortest U Q) (i j : Fin (p+1)) (le : i.val≤j.val)
    (edge : G.Adj (Q.vertex i) (Q.vertex j)) :
    i.val<j.val ∧ (j.val=i.val+1 ∨ (j.val-i.val)%2=0) ∧ slot p i.val j.val<2*p-1 := by
  have lt : i.val<j.val := by
    by_contra wrong
    have same : i=j := Fin.ext (by omega)
    exact G.loopless _ (same ▸ edge)
  have parity : j.val=i.val+1 ∨ (j.val-i.val)%2=0 := by
    by_cases adjacent : j.val=i.val+1
    · exact Or.inl adjacent
    right
    apply even_chord h (i:=i.val) (by omega) (by omega)
    rw [show i.val+(j.val-i.val)=j.val by omega,atN_val,atN_val]
    exact edge
  refine ⟨lt,parity,?_⟩
  unfold slot
  split_ifs <;> omega

private theorem same_place (G : Graph n) {U : List (Fin n)} {Q : Path G.Adj (p+1)}
    (h : Shortest U Q) {i j a b : Fin (p+1)}
    (left : G.Adj (Q.vertex i) (Q.vertex j)) (right : G.Adj (Q.vertex a) (Q.vertex b))
    (le : i.val≤j.val) (le' : a.val≤b.val)
    (same : slot p i.val j.val = slot p a.val b.val) : i=a ∧ j=b := by
  obtain ⟨l1,l2,_⟩ := position G h i j le left
  obtain ⟨r1,r2,_⟩ := position G h a b le' right
  by_cases short : j.val=i.val+1 ∨ b.val=a.val+1
  · unfold slot at same
    split_ifs at same <;> exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  rw [slot,ite_eq_right (by omega),slot,ite_eq_right (by omega)] at same
  have e1 : i.val+(j.val-i.val)=j.val := by omega
  have e2 : a.val+(j.val-i.val)=b.val := by omega
  have I : G.Adj (atN Q i.val) (atN Q (i.val+(j.val-i.val))) := by
    rw [e1,atN_val,atN_val];exact left
  have A : G.Adj (atN Q a.val) (atN Q (a.val+(j.val-i.val))) := by
    rw [e2,atN_val,atN_val];exact right
  rcases le_total i.val a.val with ord|ord
  · have near := chords_close (fun _ _ e=>G.symmetric e) h (by omega : 2≤j.val-i.val) ord (by omega) I A
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  · have near := chords_close (fun _ _ e=>G.symmetric e) h (by omega : 2≤j.val-i.val) ord (by omega) A I
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

theorem cost (G : Graph n) {U : List (Fin n)} {Q : Path G.Adj (p+1)} (h : Shortest U Q) :
    G.edgeCountIn (labels Q)≤2*p-1 := by
  classical
  let Pair := Σ i : Fin (p+1), {j : Fin (p+1) // G.Adj (Q.vertex i) (Q.vertex j)}
  have size : Fintype.card Pair=2*G.edgeCountIn (labels Q) := by
    rw [←G.degree_sum,labels,List.map_map,←List.sum_toFinset _ (List.nodup_finRange _),
      List.toFinset_finRange,Fintype.card_sigma]
    exact Finset.sum_congr rfl (fun i _=>(row G Q (Q.vertex i)).symm)
  let a := fun x : Pair=>min x.fst x.snd.val
  let b := fun x : Pair=>max x.fst x.snd.val
  have order (x : Pair) : (a x).val≤(b x).val := min_le_max
  have hit (x : Pair) : G.Adj (Q.vertex (a x)) (Q.vertex (b x)) := by
    rcases le_total x.fst x.snd.val with le|le
    · simpa only [a,b,min_eq_left le,max_eq_right le] using x.snd.property
    · simpa only [a,b,min_eq_right le,max_eq_left le] using G.symmetric x.snd.property
  let f : Pair→Bool × Fin (2*p-1) := fun x=>
    (decide (x.fst≤x.snd.val),⟨slot p (a x).val (b x).val,(position G h _ _ (order x) (hit x)).2.2⟩)
  have inj : Function.Injective f := by
    rintro ⟨i,⟨j,ij⟩⟩ ⟨s,⟨t,st⟩⟩ same
    have aligned : decide (i≤j)=decide (s≤t) := congrArg Prod.fst same
    obtain ⟨ha,hb⟩ := same_place G h (hit ⟨i,⟨j,ij⟩⟩) (hit ⟨s,⟨t,st⟩⟩)
      (order _) (order _) (congrArg (fun x=>x.snd.val) same)
    change min i j=min s t at ha
    change max i j=max s t at hb
    by_cases le : i≤j
    · have le' : s≤t := of_decide_eq_true (aligned.symm.trans (decide_eq_true le))
      rw [min_eq_left le,min_eq_left le'] at ha
      rw [max_eq_right le,max_eq_right le'] at hb
      subst s t
      rfl
    have ge : j≤ i := le_of_not_ge le
    have ge' : t≤s := le_of_not_ge (fun lt=>le (of_decide_eq_true (aligned.trans (decide_eq_true lt))))
    rw [min_eq_right ge,min_eq_right ge'] at ha
    rw [max_eq_left ge,max_eq_left ge'] at hb
    subst s t
    rfl
  have bound := Fintype.card_le_of_injective f inj
  rw [size,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at bound
  omega

#print axioms cost
#print axioms attachment

end Erdos556External.OddParityEar
