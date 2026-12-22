module
public meta import Lean.PrivateName
import all C28Long8Cache3
import all C28Long8Cache4
import all C26LongNumeric
import all C28LongCover

namespace Erdos556External.TeamC26Long8
open C28LongRuleData C26LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

macro "C26Long8Cache3Imported%" moduleName:ident declaration:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore moduleName.getId.eraseMacroScopes
    declaration.getId.eraseMacroScopes))

private theorem qRoof : 8≤9 := by decide

private def r155 : Rule 8 := ⟨1,36344967696,6,6636321,1,6,[⟨(1,2),581519485200⟩,⟨(1,3),581503695120⟩,⟨(1,4),581517396240⟩,⟨(1,5),581501606160⟩,⟨(1,6),581199751440⟩,⟨(2,3),581519512080⟩,⟨(3,4),581519880720⟩,⟨(3,5),581504152080⟩,⟨(3,6),581236765200⟩,⟨(4,5),581524795920⟩,⟨(4,6),581273137680⟩,⟨(5,6),581587710480⟩],[⟨[⟨(2,4),36344967696,2,4⟩],[]⟩,⟨[⟨(2,5),36344967696,2,5⟩],[]⟩,⟨[⟨(2,6),36329239056,2,5⟩],[]⟩]⟩
private theorem ready155 : r155.valid (C28ChordBounds.chord 1329238137221833226996962682992852994)=true :=
  C28LongCover.complete r155 (C28ChordBounds.chord 1329238137221833226996962682992852994) (by decide +kernel) (C28LongCover.check_sound r155 (by decide +kernel))
theorem value155 : Target.{u} 8 1329238137221833226996962682992852994 1329258419940924249771054043611005422 :=
  C26LongNumeric.leaf r155 (by decide) (by decide) ready155 (by decide +kernel) (by decide +kernel)
private abbrev r156 : Rule 8 :=
  C26Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r144
private theorem ready156 : r156.valid (C28ChordBounds.chord 1329238137067089541494669431219683330)=true :=
  C26Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready144
theorem value156 : Target.{u} 8 1329238137067089541494669431219683330 1329258419940924249753039026626757098 :=
  C26LongNumeric.leaf r156 (by decide) (by decide) ready156 (by decide +kernel) (by decide +kernel)
theorem value310 : Target.{u} 8 1329238137067089541494669431221780482 1329258419940923069215461504745996770 :=
  C26LongNumeric.leaf r156 (by decide) (by decide) ready156 (by decide +kernel) (by decide +kernel)
private abbrev r157 : Rule 8 :=
  C26Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r146
private theorem ready157 : r157.valid (C28ChordBounds.chord 1329238137067089541512683829729165314)=true :=
  C26Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready146
theorem value157 : Target.{u} 8 1329238137067089541512683829729165314 1329258419940924249771053425136239082 :=
  C26LongNumeric.leaf r157 (by decide) (by decide) ready157 (by decide +kernel) (by decide +kernel)
private abbrev r158 : Rule 8 :=
  C26Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r145
private theorem ready158 : r158.valid (C28ChordBounds.chord 1329238137067089541494669499939160066)=true :=
  C26Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready145
theorem value158 : Target.{u} 8 1329238137067089541494669499939160066 1329258419940924249771053493855715818 :=
  C26LongNumeric.leaf r158 (by decide) (by decide) ready158 (by decide +kernel) (by decide +kernel)
private abbrev r159 : Rule 8 :=
  C26Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r147
private theorem ready159 : r159.valid (C28ChordBounds.chord 1329238137067089541494669431219683334)=true :=
  C26Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready147
theorem value159 : Target.{u} 8 1329238137067089541494669431219683334 1329258419940924249771053493855715822 :=
  C26LongNumeric.leaf r159 (by decide) (by decide) ready159 (by decide +kernel) (by decide +kernel)
private def r160 : Rule 8 := ⟨1,36344967696,6,6566416,0,6,[⟨(0,1),581519483280⟩,⟨(0,2),581519479440⟩,⟨(0,4),581517259920⟩,⟨(0,6),580377663120⟩,⟨(1,2),581519485200⟩,⟨(1,4),581517396240⟩,⟨(1,6),580412336400⟩,⟨(2,3),581519512080⟩,⟨(2,4),581519876880⟩,⟨(2,6),581584634640⟩,⟨(3,4),581519880720⟩,⟨(3,6),581585621520⟩,⟨(4,6),581586723600⟩],[⟨[⟨(0,3),36344967696,0,3⟩,⟨(1,3),36344967696,1,3⟩],[⟨(0,3),(1,3),1,581517288336⟩]⟩]⟩
private theorem ready160 : r160.valid (C28ChordBounds.chord 1329238137067089541494669980975497218)=true :=
  C28LongCover.complete r160 (C28ChordBounds.chord 1329238137067089541494669980975497218) (by decide +kernel) (C28LongCover.check_sound r160 (by decide +kernel))
theorem value160 : Target.{u} 8 1329238137067089541494669980975497218 1329258419940924249771054043611529710 :=
  C26LongNumeric.leaf r160 (by decide) (by decide) ready160 (by decide +kernel) (by decide +kernel)
private abbrev r161 : Rule 8 :=
  C26Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r148
private theorem ready161 : r161.valid (C28ChordBounds.chord 1329238137067094263861152163425419266)=true :=
  C26Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready148
theorem value161 : Target.{u} 8 1329238137067094263861152163425419266 1329258419476697915603635010411430382 :=
  C26LongNumeric.leaf r161 (by decide) (by decide) ready161 (by decide +kernel) (by decide +kernel)
private def r162 : Rule 8 := ⟨1,36344967696,5,414769,1,6,[⟨(1,3),568386009360⟩,⟨(1,5),567782299920⟩,⟨(1,6),580412336400⟩,⟨(3,4),581519880720⟩,⟨(3,5),567897649680⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩],[⟨[⟨(1,4),36344967696,1,4⟩,⟨(3,6),36344967696,3,6⟩],[⟨(1,4),(3,6),2,9286699010320⟩]⟩,⟨[⟨(4,6),36344967696,4,6⟩],[]⟩]⟩
private theorem ready162 : r162.valid (C28ChordBounds.chord 1329238137067094263861152713181233154)=true :=
  C28LongCover.complete r162 (C28ChordBounds.chord 1329238137067094263861152713181233154) (by decide +kernel) (C28LongCover.check_sound r162 (by decide +kernel))
theorem value162 : Target.{u} 8 1329238137067094263861152713181233154 1329258419476697915603635560167244270 :=
  C26LongNumeric.leaf r162 (by decide) (by decide) ready162 (by decide +kernel) (by decide +kernel)
private def r163 : Rule 8 := ⟨1,36344967696,5,484675,3,7,[⟨(3,4),581519880720⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩],[⟨[⟨(3,5),36344967696,3,5⟩,⟨(4,6),36344967696,4,6⟩,⟨(5,7),36344967696,5,7⟩],[⟨(3,5),(4,6),2,9305656472080⟩,⟨(3,5),(5,7),1,567897912848⟩,⟨(4,6),(5,7),2,9321531585040⟩]⟩,⟨[⟨(3,6),36344967696,3,6⟩,⟨(4,7),36344967696,4,7⟩],[⟨(3,6),(4,7),2,9321243554320⟩]⟩]⟩
private theorem ready163 : r163.valid (C28ChordBounds.chord 1329238137067094263861152163429613570)=true :=
  C28LongCover.complete r163 (C28ChordBounds.chord 1329238137067094263861152163429613570) (by decide +kernel) (C28LongCover.check_sound r163 (by decide +kernel))
theorem value163 : Target.{u} 8 1329238137067094263861152163429613570 1329258419476697915603635560171438574 :=
  C26LongNumeric.leaf r163 (by decide) (by decide) ready163 (by decide +kernel) (by decide +kernel)
private def r164 : Rule 8 := ⟨1,36344967696,5,484675,3,7,[⟨(3,4),581519880720⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(4,7),572968415760⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩],[⟨[⟨(3,5),36344967696,3,5⟩,⟨(4,6),36344967696,4,6⟩],[⟨(3,5),(4,6),2,9305656472080⟩]⟩,⟨[⟨(3,6),36344967696,3,6⟩,⟨(5,7),36344967696,5,7⟩],[⟨(3,6),(5,7),2,9095254454800⟩]⟩]⟩
private theorem ready164 : r164.valid (C28ChordBounds.chord 1329238137376579273682497232150200322)=true :=
  C28LongCover.complete r164 (C28ChordBounds.chord 1329238137376579273682497232150200322) (by decide +kernel) (C28LongCover.check_sound r164 (by decide +kernel))
theorem value164 : Target.{u} 8 1329238137376579273682497232150200322 1329258419786182925424980628896219630 :=
  C26LongNumeric.leaf r164 (by decide) (by decide) ready164 (by decide +kernel) (by decide +kernel)
private abbrev r165 : Rule 8 :=
  C26Long8Cache3Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r150
private theorem ready165 : r165.valid (C28ChordBounds.chord 1329238137067095444452772880836722690)=true :=
  C26Long8Cache3Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready150
theorem value165 : Target.{u} 8 1329238137067095444452772880836722690 1329258419786184106016601346306998734 :=
  C26LongNumeric.leaf r165 (by decide) (by decide) ready165 (by decide +kernel) (by decide +kernel)
private def r166 : Rule 8 := ⟨1,36344967696,5,480306,2,7,[⟨(2,3),581519512080⟩,⟨(2,4),581519876880⟩,⟨(2,5),581504148240⟩,⟨(2,7),568386462480⟩,⟨(3,4),581519880720⟩,⟨(3,5),581504152080⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(5,7),582326956560⟩],[⟨[⟨(4,7),36344967696,4,7⟩],[]⟩]⟩
private theorem ready166 : r166.valid (C28ChordBounds.chord 1329238137067095444452772880837246978)=true :=
  C28LongCover.complete r166 (C28ChordBounds.chord 1329238137067095444452772880837246978) (by decide +kernel) (C28LongCover.check_sound r166 (by decide +kernel))
theorem value166 : Target.{u} 8 1329238137067095444452772880837246978 1329258419786184106016601346307523022 :=
  C26LongNumeric.leaf r166 (by decide) (by decide) ready166 (by decide +kernel) (by decide +kernel)
private def r167 : Rule 8 := ⟨1,36344967696,6,7754801,1,7,[⟨(1,5),581501589840⟩,⟨(1,6),581583385680⟩,⟨(1,7),582255593040⟩,⟨(3,4),581519880720⟩,⟨(3,5),581504152080⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩,⟨(5,7),582326956560⟩,⟨(6,7),582342685200⟩],[⟨[⟨(1,3),36344967696,1,3⟩],[]⟩,⟨[⟨(1,4),36344967696,1,4⟩,⟨(3,6),36344967696,3,6⟩],[⟨(1,4),(3,6),2,9305636050000⟩]⟩,⟨[⟨(4,6),36344967696,4,6⟩],[]⟩,⟨[⟨(4,7),36344967696,4,7⟩],[]⟩]⟩
private theorem ready167 : r167.valid (C28ChordBounds.chord 1329238137067095444452772880836722722)=true :=
  C28LongCover.complete r167 (C28ChordBounds.chord 1329238137067095444452772880836722722) (by decide +kernel) (C28LongCover.check_sound r167 (by decide +kernel))
theorem value167 : Target.{u} 8 1329238137067095444452772880836722722 1329258419786184106016601346307523054 :=
  C26LongNumeric.leaf r167 (by decide) (by decide) ready167 (by decide +kernel) (by decide +kernel)
private abbrev r168 : Rule 8 :=
  C26Long8Cache3Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r151
private theorem ready168 : r168.valid (C28ChordBounds.chord 1329238137221836768771824697787809794)=true :=
  C26Long8Cache3Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready151
theorem value168 : Target.{u} 8 1329238137221836768771824697787809794 1329258419940925430263595569220682158 :=
  C26LongNumeric.leaf r168 (by decide) (by decide) ready168 (by decide +kernel) (by decide +kernel)
private def r169 : Rule 8 := ⟨1,36344967696,6,7754802,2,7,[⟨(2,3),581519512080⟩,⟨(2,6),563806114320⟩,⟨(2,7),563805131280⟩,⟨(3,4),581519880720⟩,⟨(3,6),568402194960⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(4,6),581273137680⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩],[⟨[⟨(2,4),36344967696,2,4⟩,⟨(3,5),36344967696,3,5⟩],[⟨(2,4),(3,5),2,9304412557840⟩]⟩,⟨[⟨(2,5),36344967696,2,5⟩,⟨(4,7),36344967696,4,7⟩],[⟨(2,5),(4,7),2,9022239773200⟩]⟩,⟨[⟨(5,7),36344967696,5,7⟩],[]⟩]⟩
private theorem ready169 : r169.valid (C28ChordBounds.chord 1329238137221836768843882291825737730)=true :=
  C28LongCover.complete r169 (C28ChordBounds.chord 1329238137221836768843882291825737730) (by decide +kernel) (C28LongCover.check_sound r169 (by decide +kernel))
theorem value169 : Target.{u} 8 1329238137221836768843882291825737730 1329258419940925430335653163258610094 :=
  C26LongNumeric.leaf r169 (by decide) (by decide) ready169 (by decide +kernel) (by decide +kernel)
private abbrev r170 : Rule 8 :=
  C26Long8Cache3Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r152
private theorem ready170 : r170.valid (C28ChordBounds.chord 1329238137221837949363445415199113218)=true :=
  C26Long8Cache3Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready152
theorem value170 : Target.{u} 8 1329238137221837949363445415199113218 1329258419940926610927273880669913518 :=
  C26LongNumeric.leaf r170 (by decide) (by decide) ready170 (by decide +kernel) (by decide +kernel)
private def r171 : Rule 8 := ⟨1,36344967696,6,7754801,1,7,[⟨(1,5),567776204640⟩,⟨(1,6),581233154400⟩,⟨(1,7),582255592800⟩,⟨(3,4),581519880720⟩,⟨(3,6),568402194960⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(4,6),581273137680⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩],[⟨[⟨(1,3),36344967696,1,3⟩],[]⟩,⟨[⟨(1,4),36344967696,1,4⟩,⟨(3,5),36344967696,3,5⟩],[⟨(1,4),(3,5),2,9109931448160⟩]⟩,⟨[⟨(4,7),36344967696,4,7⟩],[]⟩,⟨[⟨(5,7),36344967696,5,7⟩],[]⟩]⟩
private theorem ready171 : r171.valid (C28ChordBounds.chord 1329238137221836768771824697787809858)=true :=
  C28LongCover.complete r171 (C28ChordBounds.chord 1329238137221836768771824697787809858) (by decide +kernel) (C28LongCover.check_sound r171 (by decide +kernel))
theorem value171 : Target.{u} 8 1329238137221836768771824697787809858 1329258419940926610927273880669913582 :=
  C26LongNumeric.leaf r171 (by decide) (by decide) ready171 (by decide +kernel) (by decide +kernel)
private abbrev r172 : Rule 8 :=
  C26Long8Cache3Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r157
private theorem ready172 : r172.valid (C28ChordBounds.chord 1329238137067096625044393598248026114)=true :=
  C26Long8Cache3Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready157
theorem value172 : Target.{u} 8 1329238137067096625044393598248026114 1329258419631443962289169559572447654 :=
  C26LongNumeric.leaf r172 (by decide) (by decide) ready172 (by decide +kernel) (by decide +kernel)
private def r174 : Rule 8 := ⟨1,36344967696,5,554579,3,8,[⟨(3,5),568921240080⟩,⟨(3,6),580985106960⟩,⟨(3,7),568386466320⟩,⟨(3,8),589290689040⟩,⟨(5,6),581587710480⟩,⟨(5,8),589860975120⟩,⟨(6,7),582342685200⟩,⟨(7,8),590395748880⟩],[⟨[⟨(5,7),36344967696,5,7⟩,⟨(6,8),36344967696,6,8⟩],[⟨(5,7),(6,8),2,9511093154320⟩]⟩]⟩
private theorem ready174 : r174.valid (C28ChordBounds.chord 1329238137067096625044393735686979586)=true :=
  C28LongCover.complete r174 (C28ChordBounds.chord 1329238137067096625044393735686979586) (by decide +kernel) (C28LongCover.check_sound r174 (by decide +kernel))
theorem value174 : Target.{u} 8 1329238137067096625044393735686979586 1329258419631443962289169697011401190 :=
  C26LongNumeric.leaf r174 (by decide) (by decide) ready174 (by decide +kernel) (by decide +kernel)
private def r175 : Rule 8 := ⟨1,36344967696,5,554579,3,8,[⟨(3,5),568921240080⟩,⟨(3,6),580985106960⟩,⟨(3,7),568386466320⟩,⟨(3,8),589288600080⟩,⟨(5,6),581587710480⟩,⟨(5,8),589860975120⟩,⟨(6,7),582342685200⟩,⟨(7,8),590395748880⟩],[⟨[⟨(5,7),36344967696,5,7⟩,⟨(6,8),36344967696,6,8⟩],[⟨(5,7),(6,8),2,9511093154320⟩]⟩]⟩
private theorem ready175 : r175.valid (C28ChordBounds.chord 1329238137067096625044394148003840002)=true :=
  C28LongCover.complete r175 (C28ChordBounds.chord 1329238137067096625044394148003840002) (by decide +kernel) (C28LongCover.check_sound r175 (by decide +kernel))
theorem value175 : Target.{u} 8 1329238137067096625044394148003840002 1329258419631443962289170246767215014 :=
  C26LongNumeric.leaf r175 (by decide) (by decide) ready175 (by decide +kernel) (by decide +kernel)
private def r176 : Rule 8 := ⟨1,36344967696,6,7754801,1,7,[⟨(1,3),568386009360⟩,⟨(1,5),567782299920⟩,⟨(1,6),580412336400⟩,⟨(1,7),582255592800⟩,⟨(3,4),581519880720⟩,⟨(3,5),568921240080⟩,⟨(3,6),580985106960⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩],[⟨[⟨(1,4),36344967696,1,4⟩,⟨(5,7),36344967696,5,7⟩],[⟨(1,4),(5,7),1,569370977632⟩]⟩,⟨[⟨(4,6),36344967696,4,6⟩],[]⟩,⟨[⟨(4,7),36344967696,4,7⟩],[]⟩]⟩
private theorem ready176 : r176.valid (C28ChordBounds.chord 1329238137067096625044394148003840066)=true :=
  C28LongCover.complete r176 (C28ChordBounds.chord 1329238137067096625044394148003840066) (by decide +kernel) (C28LongCover.check_sound r176 (by decide +kernel))
theorem value176 : Target.{u} 8 1329238137067096625044394148003840066 1329258419631443962289170246767215078 :=
  C26LongNumeric.leaf r176 (by decide) (by decide) ready176 (by decide +kernel) (by decide +kernel)
private def r177 : Rule 8 := ⟨1,36344967696,5,484675,3,7,[⟨(3,4),581519880720⟩,⟨(3,5),568921240080⟩,⟨(3,6),580985106960⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(4,7),572968415760⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩],[⟨[⟨(4,6),36344967696,4,6⟩,⟨(5,7),36344967696,5,7⟩],[⟨(4,6),(5,7),2,9321531585040⟩]⟩]⟩
private theorem ready177 : r177.valid (C28ChordBounds.chord 1329238137376581634865738666972807170)=true :=
  C28LongCover.complete r177 (C28ChordBounds.chord 1329238137376581634865738666972807170) (by decide +kernel) (C28LongCover.check_sound r177 (by decide +kernel))
theorem value177 : Target.{u} 8 1329238137376581634865738666972807170 1329258419940928972110515315491996070 :=
  C26LongNumeric.leaf r177 (by decide) (by decide) ready177 (by decide +kernel) (by decide +kernel)
private def r178 : Rule 8 := ⟨1,36344967696,6,7684897,1,7,[⟨(1,2),581519485200⟩,⟨(1,5),580946859360⟩,⟨(1,7),582255592800⟩,⟨(2,3),581519512080⟩,⟨(3,4),581519880720⟩,⟨(3,5),568921240080⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(4,7),572968415760⟩],[⟨[⟨(1,3),36344967696,1,3⟩,⟨(2,4),36344967696,2,4⟩],[⟨(1,3),(2,4),2,9304319080720⟩]⟩,⟨[⟨(1,4),36344967696,1,4⟩,⟨(2,5),36344967696,2,5⟩],[⟨(1,4),(2,5),2,9304411425040⟩]⟩,⟨[⟨(2,7),35810193936,2,5⟩,⟨(5,7),36344967696,5,7⟩],[⟨(2,7),(5,7),1,567784482144⟩]⟩]⟩
private theorem ready178 : r178.valid (C28ChordBounds.chord 1329238137376581634865738666972807234)=true :=
  C28LongCover.complete r178 (C28ChordBounds.chord 1329238137376581634865738666972807234) (by decide +kernel) (C28LongCover.check_sound r178 (by decide +kernel))
theorem value178 : Target.{u} 8 1329238137376581634865738666972807234 1329258419940928972110515315491996134 :=
  C26LongNumeric.leaf r178 (by decide) (by decide) ready178 (by decide +kernel) (by decide +kernel)
private abbrev r179 : Rule 8 :=
  C26Long8Cache3Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r162
private theorem ready179 : r179.valid (C28ChordBounds.chord 1329238137067096625044393598248550402)=true :=
  C26Long8Cache3Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready162
theorem value179 : Target.{u} 8 1329238137067096625044393598248550402 1329258419940928972110515315492520422 :=
  C26LongNumeric.leaf r179 (by decide) (by decide) ready179 (by decide +kernel) (by decide +kernel)
private abbrev r180 : Rule 8 :=
  C26Long8Cache3Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r163
private theorem ready180 : r180.valid (C28ChordBounds.chord 1329238137067096625044393598248026122)=true :=
  C26Long8Cache3Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready163
theorem value180 : Target.{u} 8 1329238137067096625044393598248026122 1329258419940928972110515315492520430 :=
  C26LongNumeric.leaf r180 (by decide) (by decide) ready180 (by decide +kernel) (by decide +kernel)
private abbrev r181 : Rule 8 :=
  C26Long8Cache3Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r153
private theorem ready181 : r181.valid (C28ChordBounds.chord 1329238137067094263879166561934901250)=true :=
  C26Long8Cache3Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready153
theorem value181 : Target.{u} 8 1329238137067094263879166561934901250 1329258419786184105962557601010680302 :=
  C26LongNumeric.leaf r181 (by decide) (by decide) ready181 (by decide +kernel) (by decide +kernel)
private def r182 : Rule 8 := ⟨1,36344967696,5,480306,2,7,[⟨(2,3),581519512080⟩,⟨(2,5),581486088720⟩,⟨(2,7),582273488400⟩,⟨(3,4),581519880720⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(4,7),582309261840⟩,⟨(5,7),568436601360⟩],[⟨[⟨(2,4),36344967696,2,4⟩,⟨(3,5),36344967696,3,5⟩],[⟨(2,4),(3,5),2,9304412557840⟩]⟩]⟩
private theorem ready182 : r182.valid (C28ChordBounds.chord 1329238137067094263879166561939095554)=true :=
  C28LongCover.complete r182 (C28ChordBounds.chord 1329238137067094263879166561939095554) (by decide +kernel) (C28LongCover.check_sound r182 (by decide +kernel))
theorem value182 : Target.{u} 8 1329238137067094263879166561939095554 1329258419786184105962557601014874606 :=
  C26LongNumeric.leaf r182 (by decide) (by decide) ready182 (by decide +kernel) (by decide +kernel)
private def r183 : Rule 8 := ⟨1,36344967696,5,480306,2,7,[⟨(2,3),581519512080⟩,⟨(2,5),581486088720⟩,⟨(2,7),563805131280⟩,⟨(3,4),581519880720⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(4,7),582309261840⟩,⟨(5,7),568436601360⟩],[⟨[⟨(2,4),36344967696,2,4⟩,⟨(3,5),36344967696,3,5⟩],[⟨(2,4),(3,5),2,9304412557840⟩]⟩]⟩
private theorem ready183 : r183.valid (C28ChordBounds.chord 1329238137067094263951224155972829186)=true :=
  C28LongCover.complete r183 (C28ChordBounds.chord 1329238137067094263951224155972829186) (by decide +kernel) (C28LongCover.check_sound r183 (by decide +kernel))
theorem value183 : Target.{u} 8 1329238137067094263951224155972829186 1329258419786184106034615195052802542 :=
  C26LongNumeric.leaf r183 (by decide) (by decide) ready183 (by decide +kernel) (by decide +kernel)
private abbrev r184 : Rule 8 :=
  C26Long8Cache3Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r160
private theorem ready184 : r184.valid (C28ChordBounds.chord 1329238137067096625062407996757508098)=true :=
  C26Long8Cache3Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready160
theorem value184 : Target.{u} 8 1329238137067096625062407996757508098 1329258419786186467217856629875409326 :=
  C26LongNumeric.leaf r184 (by decide) (by decide) ready184 (by decide +kernel) (by decide +kernel)
private def r186 : Rule 8 := ⟨1,36344967696,5,480305,1,7,[⟨(1,3),568386009360⟩,⟨(1,4),580414425360⟩,⟨(1,5),567782299920⟩,⟨(1,7),568381831440⟩,⟨(3,4),581519880720⟩,⟨(3,5),568432423440⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(4,7),582309261840⟩,⟨(5,7),568436601360⟩],[]⟩
private theorem ready186 : r186.valid (C28ChordBounds.chord 1329238137067094263879167111690715138)=true :=
  C28LongCover.complete r186 (C28ChordBounds.chord 1329238137067094263879167111690715138) (by decide +kernel) (C28LongCover.check_sound r186 (by decide +kernel))
theorem value186 : Target.{u} 8 1329238137067094263879167111690715138 1329258419786186467217857179631223278 :=
  C26LongNumeric.leaf r186 (by decide) (by decide) ready186 (by decide +kernel) (by decide +kernel)
private def r187 : Rule 8 := ⟨1,36344967696,6,7684896,0,7,[⟨(0,3),568385938320⟩,⟨(0,4),580126135440⟩,⟨(0,5),567776077200⟩,⟨(0,7),568381806480⟩,⟨(2,3),581519512080⟩,⟨(2,5),581486088720⟩,⟨(2,7),568381839120⟩,⟨(3,4),581519880720⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(4,7),582309261840⟩,⟨(5,7),568436601360⟩],[⟨[⟨(0,2),36344967696,0,2⟩,⟨(3,5),36344967696,3,5⟩],[⟨(0,2),(3,5),2,9095187206800⟩]⟩,⟨[⟨(2,4),36344967696,2,4⟩],[]⟩]⟩
private theorem ready187 : r187.valid (C28ChordBounds.chord 1329238137067094263879166561943289858)=true :=
  C28LongCover.complete r187 (C28ChordBounds.chord 1329238137067094263879166561943289858) (by decide +kernel) (C28LongCover.check_sound r187 (by decide +kernel))
theorem value187 : Target.{u} 8 1329238137067094263879166561943289858 1329258419786186467217857179639611886 :=
  C26LongNumeric.leaf r187 (by decide) (by decide) ready187 (by decide +kernel) (by decide +kernel)
private def r188 : Rule 8 := ⟨1,36344967696,6,7754802,2,7,[⟨(2,3),581519512080⟩,⟨(2,4),581266870800⟩,⟨(2,5),581486088720⟩,⟨(2,6),581233447440⟩,⟨(2,7),567847391760⟩,⟨(3,4),581519880720⟩,⟨(3,6),568402194960⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(4,6),581273137680⟩,⟨(4,7),582309261840⟩,⟨(5,6),581587710480⟩,⟨(5,7),568436601360⟩,⟨(6,7),582342685200⟩],[⟨[⟨(3,5),36344967696,3,5⟩],[]⟩]⟩
private theorem ready188 : r188.valid (C28ChordBounds.chord 1329238137221836768789839096297291778)=true :=
  C28LongCover.complete r188 (C28ChordBounds.chord 1329238137221836768789839096297291778) (by decide +kernel) (C28LongCover.check_sound r188 (by decide +kernel))
theorem value188 : Target.{u} 8 1329238137221836768789839096297291778 1329258419940928972128529714002002414 :=
  C26LongNumeric.leaf r188 (by decide) (by decide) ready188 (by decide +kernel) (by decide +kernel)
private abbrev r189 : Rule 8 :=
  C26Long8Cache3Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r175
private theorem ready189 : r189.valid (C28ChordBounds.chord 1329238137067094263870159362680160258)=true :=
  C26Long8Cache3Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready175
theorem value189 : Target.{u} 8 1329238137067094263870159362680160258 1329258419786182925433987278390952430 :=
  C26LongNumeric.leaf r189 (by decide) (by decide) ready189 (by decide +kernel) (by decide +kernel)
private abbrev r190 : Rule 8 :=
  C26Long8Cache3Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r177
private theorem ready190 : r190.valid (C28ChordBounds.chord 1329238137067094263888173761189642242)=true :=
  C26Long8Cache3Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready177
theorem value190 : Target.{u} 8 1329238137067094263888173761189642242 1329258419786182925452001676900434410 :=
  C26LongNumeric.leaf r190 (by decide) (by decide) ready190 (by decide +kernel) (by decide +kernel)
private def r191 : Rule 8 := ⟨1,36344967696,5,475937,1,7,[⟨(1,2),581519485200⟩,⟨(1,3),581519511840⟩,⟨(1,4),581518528800⟩,⟨(1,7),568334979360⟩,⟨(2,3),581519512080⟩,⟨(2,4),581518529040⟩,⟨(2,7),568334979600⟩,⟨(3,4),581519880720⟩,⟨(3,7),568386466320⟩,⟨(4,7),569475674640⟩],[]⟩
private theorem ready191 : r191.valid (C28ChordBounds.chord 1329238137067094263888173761189642246)=true :=
  C28LongCover.complete r191 (C28ChordBounds.chord 1329238137067094263888173761189642246) (by decide +kernel) (C28LongCover.check_sound r191 (by decide +kernel))
theorem value191 : Target.{u} 8 1329238137067094263888173761189642246 1329258419786182925452001676900434414 :=
  C26LongNumeric.leaf r191 (by decide) (by decide) ready191 (by decide +kernel) (by decide +kernel)
private def r192 : Rule 8 := ⟨1,36344967696,5,480306,2,7,[⟨(2,3),581519512080⟩,⟨(2,4),581518529040⟩,⟨(2,5),581501817360⟩,⟨(2,7),567831663120⟩,⟨(3,4),581519880720⟩,⟨(3,5),581504152080⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(4,7),582310244880⟩,⟨(5,7),582326956560⟩],[]⟩
private theorem ready192 : r192.valid (C28ChordBounds.chord 1329238137067095444461780080091463682)=true :=
  C28LongCover.complete r192 (C28ChordBounds.chord 1329238137067095444461780080091463682) (by decide +kernel) (C28LongCover.check_sound r192 (by decide +kernel))
theorem value192 : Target.{u} 8 1329238137067095444461780080091463682 1329258419786184106043622394311737838 :=
  C26LongNumeric.leaf r192 (by decide) (by decide) ready192 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC26Long8
