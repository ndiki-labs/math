module
public meta import Lean.PrivateName
import all C8PentagonPathRestriction

/-! Christian Hissibini, private. An exterior set of vertices with two
attachments to a pentagon has few internal and outgoing edges. -/
namespace Erdos556External.C8PentagonExteriorBounds
open RamseyC9 ExteriorBlockReduction C8PentagonPair C8PentagonPathRestriction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

private noncomputable def neighbours {n : Nat} (G : Graph n) (xs : List (Fin n)) (v : Fin n) :=
  xs.filter (fun w=>by classical exact decide (G.Adj v w))

private theorem neighbour_len {n : Nat} (G : Graph n) (xs : List (Fin n)) (v : Fin n) :
    (neighbours G xs v).length=G.degreeIn xs v := by
  classical
  exact List.countP_eq_length_filter.symm

private theorem neighbour_mem {n : Nat} {G : Graph n} {xs : List (Fin n)} {v w : Fin n} :
    w∈neighbours G xs v ↔ w∈xs ∧ G.Adj v w := by
  classical
  simp [neighbours]

private theorem pick {n : Nat} (G : Graph n) (xs banned : List (Fin n)) (nd : xs.Nodup)
    (v : Fin n) (enough : banned.length<G.degreeIn xs v) :
    ∃ w∈xs,G.Adj v w ∧ w∉banned := by
  classical
  by_contra no
  have sub : neighbours G xs v⊆banned := by
    intro w known
    obtain ⟨mem,edge⟩ := neighbour_mem.mp known
    by_contra excluded
    exact no ⟨w,mem,edge,excluded⟩
  have cap := (List.Nodup.length_le_of_subset (nd.filter (fun w=>decide (G.Adj v w)))) sub
  change (neighbours G xs v).length ≤ banned.length at cap
  rw [neighbour_len] at cap
  omega

private theorem distinct {n : Nat} {G : Graph n} {u v : Fin n} (edge : G.Adj u v) : u≠v :=
  fun eq=>G.loopless v (eq ▸ edge)

macro "exteriorPairFact%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8PentagonPair h.getId))

private theorem leaf {n : Nat} (G : Graph n) (P : Pentagon G)
    (nt : ¬ContainsExact G 3) (ne : ¬ContainsExact G 8)
    (D : List (Fin n)) (nd : D.Nodup) (nonempty : D≠[])
    (strong : ∀ x∈D,x∉P.list ∧ G.degreeIn P.list x=2) :
    ∃ x∈D,G.degreeIn D x≤1 := by
  classical
  by_contra none
  have big (x : Fin n) (hx : x∈D) : 2≤G.degreeIn D x := by
    by_contra h
    exact none ⟨x,hx,by omega⟩
  obtain ⟨b,bD⟩ : ∃ b,b∈D := by
    cases D with
    | nil => contradiction
    | cons b xs => exact ⟨b,by simp⟩
  obtain ⟨a,aD,ba,_⟩ := pick G D [] nd b (by have h:=big b bD; simp only [List.length_nil,List.length_cons];omega)
  obtain ⟨c,cD,bc,cAway⟩ := pick G D [a] nd b (by have h:=big b bD; simp only [List.length_nil,List.length_cons];omega)
  obtain ⟨d,dD,cd,dAway⟩ := pick G D [b] nd c (by have h:=big c cD; simp only [List.length_nil,List.length_cons];omega)
  have ca : c≠a := by simpa using cAway
  have db : d≠b := by simpa using dAway
  have da : d≠a := by
    intro eq
    exact nt ((exteriorPairFact% Erdos556External.C8PentagonPair.triangle) G
      (G.symmetric ba) bc (eq ▸ cd))
  have pathDistinct : [a,b,c,d].Nodup := by
    simp [ (distinct ba).symm,ca.symm,da.symm,distinct bc,db.symm,distinct cd ]
  let path := pathThree G a b c d pathDistinct (G.symmetric ba) bc cd
  have fresh (i : Fin 4) : path.vertex i∉P.list := by
    apply (strong _ ?_).1
    change [a,b,c,d][i.val]∈D
    have all : [a,b,c,d]⊆D := by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> assumption
    exact all (List.getElem_mem i.isLt)
  exact no_path G P nt ne path (Or.inl rfl) fresh (strong a aD).2 (strong d dD).2

theorem inside {n : Nat} (G : Graph n) (P : Pentagon G)
    (nt : ¬ContainsExact G 3) (ne : ¬ContainsExact G 8)
    (D : List (Fin n)) (nd : D.Nodup)
    (strong : ∀ v∈D,v∉P.list ∧ G.degreeIn P.list v=2) :
    G.edgeCountIn D≤D.length-1 := by
  suffices ∀ k,∀ R : List (Fin n),R.length=k → R.Nodup →
      (∀ v∈R,v∉P.list ∧ G.degreeIn P.list v=2) → G.edgeCountIn R≤k-1 by
    exact this D.length D rfl nd strong
  intro k
  induction k using Nat.strongRecOn with
  | ind k smaller =>
    intro R size nodup paid
    by_cases empty : R=[]
    · simp [empty,Graph.edgeCountIn]
    obtain ⟨v,mem,low⟩ := leaf G P nt ne R nodup empty paid
    have remove := G.edgeCountIn_erase mem
    have cutSize : (R.erase v).length+1=k := by
      have little := List.length_erase_of_mem mem
      have positive : 0<R.length := List.length_pos_iff.mpr empty
      omega
    have cap := smaller (R.erase v).length (by omega) _ rfl (nodup.erase _)
      (fun w hw=>paid w (List.mem_of_mem_erase hw))
    have lowTiny := G.degreeIn_le_pred_length mem
    omega

private theorem heavySeparate {n : Nat} (G : Graph n) (P : Pentagon G)
    (nt : ¬ContainsExact G 3) (ne : ¬ContainsExact G 8)
    (D : List (Fin n)) (nd : D.Nodup)
    (strong : ∀ v∈D,v∉P.list ∧ G.degreeIn P.list v=2)
    {a b : Fin n} (aD : a∉D) (bD : b∉D) (aP : a∉P.list) (bP : b∉P.list) (different : a≠b)
    (aa : 3≤G.degreeIn D a) (bb : 3≤G.degreeIn D b) :
    ∀ z,z∈neighbours G D a → z∈neighbours G D b → False := by
  intro z za zb
  obtain ⟨zD,az⟩ := neighbour_mem.mp za
  obtain ⟨_,bz⟩ := neighbour_mem.mp zb
  obtain ⟨x,xD,ax,xOut⟩ := pick G D [z] nd a (by simpa using (show 1<G.degreeIn D a by omega))
  obtain ⟨y,yD,byy,yOut⟩ := pick G D [z,x] nd b (by simpa using (show 2<G.degreeIn D b by omega))
  have xz : x≠z := by simpa using xOut
  have extra : y≠z ∧ y≠x := by simpa using yOut
  have awayA (v : Fin n) (mem : v∈D) : a≠v := fun eq=>aD (eq.symm ▸ mem)
  have awayB (v : Fin n) (mem : v∈D) : b≠v := fun eq=>bD (eq.symm ▸ mem)
  have nodup : [x,a,z,b,y].Nodup := by
    simp [(awayA x xD).symm,xz,(awayB x xD).symm,extra.2.symm,awayA z zD,
      different,awayA y yD,(awayB z zD).symm,extra.1.symm,awayB y yD]
  let path := pathFour G x a z b y nodup (G.symmetric ax) az (G.symmetric bz) byy
  have fresh (i : Fin 5) : path.vertex i∉P.list := by
    change [x,a,z,b,y][i.val]∉P.list
    have every : ∀ w∈[x,a,z,b,y],w∉P.list := by
      intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with e|e|e|e|e
      · exact e.symm ▸ (strong x xD).1
      · exact e.symm ▸ aP
      · exact e.symm ▸ (strong z zD).1
      · exact e.symm ▸ bP
      exact e.symm ▸ (strong y yD).1
    exact every _ (List.getElem_mem i.isLt)
  exact no_path G P nt ne path (Or.inr rfl) fresh (strong x xD).2 (strong y yD).2

private theorem bagLen {n : Nat} (G : Graph n) (D xs : List (Fin n)) :
    (xs.flatMap (neighbours G D)).length=(xs.map (G.degreeIn D)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,neighbour_len,ih]

private theorem bagNodup {n : Nat} (G : Graph n) (D xs : List (Fin n)) (ndD : D.Nodup) (nd : xs.Nodup)
    (apart : ∀ a∈xs,∀ b∈xs,a≠b → ∀ z,z∈neighbours G D a → z∈neighbours G D b → False) :
    (xs.flatMap (neighbours G D)).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    apply List.nodup_append.mpr
    exact ⟨ndD.filter _,ih tail (fun u hu v hv=>apart u (List.mem_cons_of_mem _ hu) v
      (List.mem_cons_of_mem _ hv)),by
      intro x hx y hy eq
      obtain ⟨b,mem,hit⟩ := List.mem_flatMap.mp hy
      exact apart a (by simp) b (List.mem_cons_of_mem _ mem) (fun e=>fresh (e.symm ▸ mem))
        x hx (eq.symm ▸ hit)⟩

private theorem sum_trimmed {n : Nat} (G : Graph n) (D xs : List (Fin n)) :
    (xs.map (G.degreeIn D)).sum ≤
      2*xs.length+((xs.filter (fun v=>decide (3≤G.degreeIn D v))).map (G.degreeIn D)).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    by_cases large : 3≤G.degreeIn D a
    · simp only [List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true large,if_true,List.length_cons]
      omega
    · simp only [List.map_cons,List.sum_cons,List.filter_cons,decide_eq_false_iff_not.mpr large,
        Bool.false_eq_true,ite_false,List.length_cons]
      omega

theorem across {n : Nat} (G : Graph n) (P : Pentagon G)
    (nt : ¬ContainsExact G 3) (ne : ¬ContainsExact G 8)
    (D W : List (Fin n)) (ndD : D.Nodup) (ndW : W.Nodup)
    (strong : ∀ v∈D,v∉P.list ∧ G.degreeIn P.list v=2)
    (others : ∀ v∈W,v∉P.list ∧ v∉D) :
    (W.map (G.degreeIn D)).sum≤D.length+2*W.length := by
  let heavy := W.filter (fun v=>decide (3≤G.degreeIn D v))
  have condition (v : Fin n) (mem : v∈heavy) : (v∉P.list ∧ v∉D) ∧ 3≤G.degreeIn D v := by
    have check := List.mem_filter.mp mem
    exact ⟨others v check.1,of_decide_eq_true check.2⟩
  have once := bagNodup G D heavy ndD (ndW.filter _) (by
    intro a aMem b bMem different
    obtain ⟨⟨aP,aD⟩,aa⟩ := condition a aMem
    obtain ⟨⟨bP,bD⟩,bb⟩ := condition b bMem
    exact heavySeparate G P nt ne D ndD strong aD bD aP bP different aa bb)
  have cap := once.length_le_of_subset (show heavy.flatMap (neighbours G D)⊆D by
    intro z mem
    obtain ⟨v,_,hit⟩ := List.mem_flatMap.mp mem
    exact (neighbour_mem.mp hit).1)
  rw [bagLen] at cap
  have loose := sum_trimmed G D W
  change (W.map (G.degreeIn D)).sum≤2*W.length+(heavy.map (G.degreeIn D)).sum at loose
  omega

#print axioms inside
#print axioms across
end Erdos556External.C8PentagonExteriorBounds
