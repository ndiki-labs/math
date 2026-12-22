module
import all C28LongNumeric
import all C28LongCover
import all C28Q7Pressure

namespace Erdos556External.TeamC28Long7
open C28LongRuleData C28LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private def r322 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(0,2),31763665536⟩,⟨(0,5),31694472576⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,5),31694804016⟩,⟨(2,7),32249239056⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,7),32285004336⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,3),1985229328,0,3⟩,⟨(5,7),1985229328,5,7⟩],[⟨(0,3),(5,7),1,32570942336⟩]⟩,⟨[⟨(1,3),1985229328,1,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready322 : r322.valid (C28ChordBounds.chord 10141282173668590862233504579594)=true :=
  C28LongCover.complete r322 (C28ChordBounds.chord 10141282173668590862233504579594) (by decide +kernel) (C28LongCover.check_sound r322 (by decide +kernel))
theorem value322 : Target.{u} 7 10141282173668590862233504579594 10141436916173528556365632241866 :=
  C28LongNumeric.leaf r322 (by decide) (by decide) ready322 (by decide +kernel) (by decide +kernel)
private def r324 : Rule 7 := ⟨1,1985229328,5,410401,1,6,[⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(1,6),31229219376⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,6),31229223696⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩],[⟨[⟨(1,3),1985229328,1,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready324 : r324.valid (C28ChordBounds.chord 10141282176029774103668322992138)=true :=
  C28LongCover.complete r324 (C28ChordBounds.chord 10141282176029774103668322992138) (by decide +kernel) (C28LongCover.check_sound r324 (by decide +kernel))
theorem value324 : Target.{u} 7 10141282176029774103668322992138 10141436918534711797800454848718 :=
  C28LongNumeric.leaf r324 (by decide) (by decide) ready324 (by decide +kernel) (by decide +kernel)
private def r325 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,6),30742496016⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,5),1985229328,2,5⟩,⟨(3,6),1985229328,3,6⟩],[⟨(2,5),(3,6),2,509276946960⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩]⟩
private theorem ready325 : r325.valid (C28ChordBounds.chord 10141282173668590862783256199170)=true :=
  C28LongCover.complete r325 (C28ChordBounds.chord 10141282173668590862783256199170) (by decide +kernel) (C28LongCover.check_sound r325 (by decide +kernel))
theorem value325 : Target.{u} 7 10141282173668590862783256199178 10141436918534711798350210662606 :=
  C28LongNumeric.leaf r325 (by decide) (by decide) ready325 (by decide +kernel) (by decide +kernel)
private def r326 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,6),31811777616⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,5),1985229328,2,5⟩,⟨(3,6),1985229328,3,6⟩],[⟨(2,5),(3,6),2,509276946960⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩]⟩
private theorem ready326 : r326.valid (C28ChordBounds.chord 10141282173668590862233500385314)=true :=
  C28LongCover.complete r326 (C28ChordBounds.chord 10141282173668590862233500385314) (by decide +kernel) (C28LongCover.check_sound r326 (by decide +kernel))
theorem value326 : Target.{u} 7 10141282173668590862233500385322 10141436918534711798350210662638 :=
  C28LongNumeric.leaf r326 (by decide) (by decide) ready326 (by decide +kernel) (by decide +kernel)
private def r328 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(1,5),31748264496⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31748272656⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,3),(2,4),2,508225009680⟩,⟨(1,3),(2,5),2,507973351440⟩,⟨(2,4),(2,5),1,31768871984⟩]⟩]⟩
private theorem ready328 : r328.valid (C28ChordBounds.chord 10141282174849182482950911164426)=true :=
  C28LongCover.complete r328 (C28ChordBounds.chord 10141282174849182482950911164426) (by decide +kernel) (C28LongCover.check_sound r328 (by decide +kernel))
theorem value328 : Target.{u} 7 10141282174849182482950911164426 10141436919715303419205060919534 :=
  C28LongNumeric.leaf r328 (by decide) (by decide) ready328 (by decide +kernel) (by decide +kernel)
private def r329 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,6),30375564336⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(2,5),1985229328,2,5⟩,⟨(3,6),1985229328,3,6⟩],[⟨(2,4),(2,5),1,31768871984⟩,⟨(2,4),(3,6),2,486006942000⟩,⟨(2,5),(3,6),2,509276946960⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩]⟩
private theorem ready329 : r329.valid (C28ChordBounds.chord 10141282173668590862233508249610)=true :=
  C28LongCover.complete r329 (C28ChordBounds.chord 10141282173668590862233508249610) (by decide +kernel) (C28LongCover.check_sound r329 (by decide +kernel))
theorem value329 : Target.{u} 7 10141282173668590862233508249610 10141436918534711798350219051246 :=
  C28LongNumeric.leaf r329 (by decide) (by decide) ready329 (by decide +kernel) (by decide +kernel)
private def r330 : Rule 7 := ⟨1,1985229328,5,410401,1,6,[⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(1,6),31810802736⟩,⟨(2,3),31763694096⟩,⟨(2,6),30375564336⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,6),30372430896⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩]⟩
private theorem ready330 : r330.valid (C28ChordBounds.chord 10141282173668590862370947203082)=true :=
  C28LongCover.complete r330 (C28ChordBounds.chord 10141282173668590862370947203082) (by decide +kernel) (C28LongCover.check_sound r330 (by decide +kernel))
theorem value330 : Target.{u} 7 10141282173668590862370947203082 10141436918534711798487658004718 :=
  C28LongNumeric.leaf r330 (by decide) (by decide) ready330 (by decide +kernel) (by decide +kernel)
private def r331 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(1,5),31748264496⟩,⟨(2,3),31763694096⟩,⟨(2,5),30375502896⟩,⟨(3,4),31764001296⟩,⟨(3,5),31748272656⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩]⟩
private theorem ready331 : r331.valid (C28ChordBounds.chord 10141282174849182482950919553034)=true :=
  C28LongCover.complete r331 (C28ChordBounds.chord 10141282174849182482950919553034) (by decide +kernel) (C28LongCover.check_sound r331 (by decide +kernel))
theorem value331 : Target.{u} 7 10141282174849182482950919553034 10141436919715303419205069308142 :=
  C28LongNumeric.leaf r331 (by decide) (by decide) ready331 (by decide +kernel) (by decide +kernel)
private def r332 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31763993136⟩,⟨(1,5),31767733296⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(4,5),31767933456⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(2,4),(2,5),1,31768871984⟩]⟩]⟩
private theorem ready332 : r332.valid (C28ChordBounds.chord 10141282173668590862302219337738)=true :=
  C28LongCover.complete r332 (C28ChordBounds.chord 10141282173668590862302219337738) (by decide +kernel) (C28LongCover.check_sound r332 (by decide +kernel))
theorem value332 : Target.{u} 7 10141282173668590862302219337738 10141436919715303419273788260590 :=
  C28LongNumeric.leaf r332 (by decide) (by decide) ready332 (by decide +kernel) (by decide +kernel)
theorem value404 : Target.{u} 7 10141282173668590862302219337754 10141282177210374732615794295038 :=
  C28LongNumeric.leaf r332 (by decide) (by decide) ready332 (by decide +kernel) (by decide +kernel)
private def r333 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31763993136⟩,⟨(1,5),31767733296⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,5),31767806736⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(4,5),31767933456⟩],[]⟩
private theorem ready333 : r333.valid (C28ChordBounds.chord 10141282173668590862302219862026)=true :=
  C28LongCover.complete r333 (C28ChordBounds.chord 10141282173668590862302219862026) (by decide +kernel) (C28LongCover.check_sound r333 (by decide +kernel))
theorem value333 : Target.{u} 7 10141282173668590862302219862026 10141436919715303419273788784878 :=
  C28LongNumeric.leaf r333 (by decide) (by decide) ready333 (by decide +kernel) (by decide +kernel)
private def r334 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(3,5),2,508302754320⟩]⟩,⟨[⟨(2,5),1985229328,2,5⟩,⟨(3,6),1985229328,3,6⟩],[⟨(2,5),(3,6),2,509276946960⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready334 : r334.valid (C28ChordBounds.chord 10141282173668626891030518824962)=true :=
  C28LongCover.complete r334 (C28ChordBounds.chord 10141282173668626891030518824962) (by decide +kernel) (C28LongCover.check_sound r334 (by decide +kernel))
theorem value334 : Target.{u} 7 10141282173668626891030518824962 10141436917354147199230567776486 :=
  C28LongNumeric.leaf r334 (by decide) (by decide) ready334 (by decide +kernel) (by decide +kernel)
private def r335 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(3,5),2,508302754320⟩]⟩,⟨[⟨(2,5),1985229328,2,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(2,5),(4,6),2,495152628240⟩]⟩]⟩
private theorem ready335 : r335.valid (C28ChordBounds.chord 10141282176029810132465341431810)=true :=
  C28LongCover.complete r335 (C28ChordBounds.chord 10141282176029810132465341431810) (by decide +kernel) (C28LongCover.check_sound r335 (by decide +kernel))
theorem value335 : Target.{u} 7 10141282176029810132465341431810 10141436919715330440665390383334 :=
  C28LongNumeric.leaf r335 (by decide) (by decide) ready335 (by decide +kernel) (by decide +kernel)
private def r336 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814136336⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,5),1985229328,2,5⟩,⟨(3,6),1985229328,3,6⟩],[⟨(2,5),(3,6),2,509276946960⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready336 : r336.valid (C28ChordBounds.chord 10141282173668635898229773565954)=true :=
  C28LongCover.complete r336 (C28ChordBounds.chord 10141282173668635898229773565954) (by decide +kernel) (C28LongCover.check_sound r336 (by decide +kernel))
theorem value336 : Target.{u} 7 10141282173668635898229773565954 10141436919715339447864645124326 :=
  C28LongNumeric.leaf r336 (by decide) (by decide) ready336 (by decide +kernel) (by decide +kernel)
private def r337 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),30945989136⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(3,5),2,508302754320⟩]⟩,⟨[⟨(2,5),1985229328,2,5⟩],[]⟩]⟩
private theorem ready337 : r337.valid (C28ChordBounds.chord 10141282173668626891167957778434)=true :=
  C28LongCover.complete r337 (C28ChordBounds.chord 10141282173668626891167957778434) (by decide +kernel) (C28LongCover.check_sound r337 (by decide +kernel))
theorem value337 : Target.{u} 7 10141282173668626891167957778434 10141436919715321433603574595814 :=
  C28LongNumeric.leaf r337 (by decide) (by decide) ready337 (by decide +kernel) (by decide +kernel)
private def r338 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,4),30976279056⟩,⟨(2,5),31730270736⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),30979412496⟩,⟨(5,6),31815119376⟩],[⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready338 : r338.valid (C28ChordBounds.chord 10141282173668644905566467260418)=true :=
  C28LongCover.complete r338 (C28ChordBounds.chord 10141282173668644905566467260418) (by decide +kernel) (C28LongCover.check_sound r338 (by decide +kernel))
theorem value338 : Target.{u} 7 10141282173668644905566467260418 10141436919715339448002084077798 :=
  C28LongNumeric.leaf r338 (by decide) (by decide) ready338 (by decide +kernel) (by decide +kernel)
private def r339 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31010931216⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,4),1985229328,2,4⟩],[]⟩,⟨[⟨(2,5),1985229328,2,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(2,5),(4,6),2,495152628240⟩]⟩]⟩
private theorem ready339 : r339.valid (C28ChordBounds.chord 10141282173668626891099238301698)=true :=
  C28LongCover.complete r339 (C28ChordBounds.chord 10141282173668626891099238301698) (by decide +kernel) (C28LongCover.check_sound r339 (by decide +kernel))
theorem value339 : Target.{u} 7 10141282173668626891099238301698 10141436919715330440734109860070 :=
  C28LongNumeric.leaf r339 (by decide) (by decide) ready339 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC28Long7
