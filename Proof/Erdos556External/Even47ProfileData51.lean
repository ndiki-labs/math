module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 51. -/
namespace Erdos556External.Even47ProfileData51

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<203 then
    if s<101 then
      if s<50 then
        if s<25 then
          if s<12 then
            if s<6 then
              if s<3 then
                if s<1 then
                  0
                else
                  0+1*(s-1)
              else
                if s<4 then
                  3
                else
                  6+4*(s-4)
            else
              if s<9 then
                if s<7 then
                  15
                else
                  21+7*(s-7)
              else
                if s<10 then
                  36
                else
                  45+10*(s-10)
          else
            if s<18 then
              if s<15 then
                if s<13 then
                  66
                else
                  78+13*(s-13)
              else
                if s<16 then
                  105
                else
                  120+16*(s-16)
            else
              if s<21 then
                if s<19 then
                  153
                else
                  171+19*(s-19)
              else
                if s<23 then
                  210+21*(s-21)
                else
                  253+23*(s-23)
        else
          if s<37 then
            if s<31 then
              if s<28 then
                if s<26 then
                  300
                else
                  325+26*(s-26)
              else
                if s<29 then
                  378
                else
                  406+29*(s-29)
            else
              if s<34 then
                if s<32 then
                  465
                else
                  496+32*(s-32)
              else
                if s<35 then
                  561
                else
                  595+35*(s-35)
          else
            if s<43 then
              if s<40 then
                if s<38 then
                  666
                else
                  703+38*(s-38)
              else
                if s<41 then
                  780
                else
                  820+41*(s-41)
            else
              if s<46 then
                if s<44 then
                  903
                else
                  946+44*(s-44)
              else
                if s<48 then
                  1035+46*(s-46)
                else
                  1128+48*(s-48)
      else
        if s<75 then
          if s<62 then
            if s<56 then
              if s<53 then
                if s<51 then
                  1225
                else
                  1275+51*(s-51)
              else
                if s<54 then
                  1378
                else
                  1431+54*(s-54)
            else
              if s<59 then
                if s<57 then
                  1540
                else
                  1596+57*(s-57)
              else
                if s<60 then
                  1711
                else
                  1770+60*(s-60)
          else
            if s<68 then
              if s<65 then
                if s<63 then
                  1891
                else
                  1953+63*(s-63)
              else
                if s<66 then
                  2080
                else
                  2145+66*(s-66)
            else
              if s<71 then
                if s<69 then
                  2278
                else
                  2346+69*(s-69)
              else
                if s<73 then
                  2485+71*(s-71)
                else
                  2628+73*(s-73)
        else
          if s<88 then
            if s<81 then
              if s<78 then
                if s<76 then
                  2775
                else
                  2850+76*(s-76)
              else
                if s<79 then
                  3003
                else
                  3081+79*(s-79)
            else
              if s<84 then
                if s<82 then
                  3240
                else
                  3321+82*(s-82)
              else
                if s<86 then
                  3486+84*(s-84)
                else
                  3655+86*(s-86)
          else
            if s<94 then
              if s<91 then
                if s<89 then
                  3828
                else
                  3916+89*(s-89)
              else
                if s<92 then
                  4095
                else
                  4186+92*(s-92)
            else
              if s<97 then
                if s<95 then
                  4371
                else
                  4465+95*(s-95)
              else
                if s<99 then
                  4656+97*(s-97)
                else
                  4851+99*(s-99)
    else
      if s<152 then
        if s<126 then
          if s<113 then
            if s<107 then
              if s<104 then
                if s<102 then
                  5050
                else
                  5051+2*(s-102)
              else
                if s<105 then
                  5056
                else
                  5060+5*(s-105)
            else
              if s<110 then
                if s<108 then
                  5071
                else
                  5078+8*(s-108)
              else
                if s<111 then
                  5095
                else
                  5105+11*(s-111)
          else
            if s<119 then
              if s<116 then
                if s<114 then
                  5128
                else
                  5141+14*(s-114)
              else
                if s<117 then
                  5170
                else
                  5186+17*(s-117)
            else
              if s<122 then
                if s<120 then
                  5221
                else
                  5240+20*(s-120)
              else
                if s<124 then
                  5281+22*(s-122)
                else
                  5326+24*(s-124)
        else
          if s<139 then
            if s<132 then
              if s<129 then
                if s<127 then
                  5375
                else
                  5401+27*(s-127)
              else
                if s<130 then
                  5456
                else
                  5485+30*(s-130)
            else
              if s<135 then
                if s<133 then
                  5546
                else
                  5578+33*(s-133)
              else
                if s<137 then
                  5645+35*(s-135)
                else
                  5716+37*(s-137)
          else
            if s<145 then
              if s<142 then
                if s<140 then
                  5791
                else
                  5830+40*(s-140)
              else
                if s<143 then
                  5911
                else
                  5953+43*(s-143)
            else
              if s<148 then
                if s<146 then
                  6040
                else
                  6085+46*(s-146)
              else
                if s<150 then
                  6178+48*(s-148)
                else
                  6275+50*(s-150)
      else
        if s<177 then
          if s<164 then
            if s<158 then
              if s<155 then
                if s<153 then
                  6376
                else
                  6428+53*(s-153)
              else
                if s<156 then
                  6535
                else
                  6590+56*(s-156)
            else
              if s<161 then
                if s<159 then
                  6703
                else
                  6761+59*(s-159)
              else
                if s<162 then
                  6880
                else
                  6941+62*(s-162)
          else
            if s<170 then
              if s<167 then
                if s<165 then
                  7066
                else
                  7130+65*(s-165)
              else
                if s<168 then
                  7261
                else
                  7328+68*(s-168)
            else
              if s<173 then
                if s<171 then
                  7465
                else
                  7535+71*(s-171)
              else
                if s<175 then
                  7678+73*(s-173)
                else
                  7825+75*(s-175)
        else
          if s<190 then
            if s<183 then
              if s<180 then
                if s<178 then
                  7976
                else
                  8053+78*(s-178)
              else
                if s<181 then
                  8210
                else
                  8290+81*(s-181)
            else
              if s<186 then
                if s<184 then
                  8453
                else
                  8536+84*(s-184)
              else
                if s<188 then
                  8705+86*(s-186)
                else
                  8878+88*(s-188)
          else
            if s<196 then
              if s<193 then
                if s<191 then
                  9055
                else
                  9145+91*(s-191)
              else
                if s<194 then
                  9328
                else
                  9421+94*(s-194)
            else
              if s<199 then
                if s<197 then
                  9610
                else
                  9706+97*(s-197)
              else
                if s<201 then
                  9901+99*(s-199)
                else
                  10100+101*(s-201)
  else
    if s<304 then
      if s<253 then
        if s<228 then
          if s<215 then
            if s<209 then
              if s<206 then
                if s<204 then
                  10451
                else
                  10507+57*(s-204)
              else
                10621+57*(s-206)
            else
              if s<212 then
                10793+58*(s-209)
              else
                10967+59*(s-212)
          else
            if s<221 then
              if s<218 then
                if s<216 then
                  11144
                else
                  11203+60*(s-216)
              else
                11323+60*(s-218)
            else
              if s<224 then
                11504+61*(s-221)
              else
                11687+62*(s-224)
        else
          if s<240 then
            if s<234 then
              if s<231 then
                11935+63*(s-228)
              else
                if s<232 then
                  12124
                else
                  12187+64*(s-232)
            else
              if s<237 then
                12315+64*(s-234)
              else
                12508+65*(s-237)
          else
            if s<246 then
              if s<243 then
                12703+66*(s-240)
              else
                if s<244 then
                  12901
                else
                  12967+67*(s-244)
            else
              if s<249 then
                13101+67*(s-246)
              else
                13303+68*(s-249)
      else
        if s<278 then
          if s<265 then
            if s<259 then
              if s<256 then
                13576+69*(s-253)
              else
                13783+70*(s-256)
            else
              if s<262 then
                if s<260 then
                  13993
                else
                  14063+71*(s-260)
              else
                14205+71*(s-262)
          else
            if s<271 then
              if s<268 then
                14419+72*(s-265)
              else
                14635+73*(s-268)
            else
              if s<274 then
                if s<272 then
                  14854
                else
                  14927+74*(s-272)
              else
                if s<276 then
                  15075+74*(s-274)
                else
                  15223+79*(s-276)
        else
          if s<291 then
            if s<284 then
              if s<281 then
                if s<279 then
                  15401
                else
                  15501+75*(s-279)
              else
                15652+76*(s-281)
            else
              if s<287 then
                15880+77*(s-284)
              else
                if s<289 then
                  16111+77*(s-287)
                else
                  16266+78*(s-289)
          else
            if s<297 then
              if s<294 then
                if s<292 then
                  16422
                else
                  16500+79*(s-292)
              else
                16658+79*(s-294)
            else
              if s<300 then
                16896+80*(s-297)
              else
                17136+81*(s-300)
    else
      if s<355 then
        if s<329 then
          if s<316 then
            if s<310 then
              if s<307 then
                17460+82*(s-304)
              else
                if s<308 then
                  17706
                else
                  17788+83*(s-308)
            else
              if s<313 then
                17954+83*(s-310)
              else
                18204+84*(s-313)
          else
            if s<322 then
              if s<319 then
                18456+85*(s-316)
              else
                if s<320 then
                  18711
                else
                  18796+86*(s-320)
            else
              if s<325 then
                18968+86*(s-322)
              else
                19227+87*(s-325)
        else
          if s<342 then
            if s<335 then
              if s<332 then
                19576+88*(s-329)
              else
                19840+89*(s-332)
            else
              if s<338 then
                if s<336 then
                  20107
                else
                  20196+90*(s-336)
              else
                if s<340 then
                  20376+90*(s-338)
                else
                  20556+91*(s-340)
          else
            if s<348 then
              if s<345 then
                20738+91*(s-342)
              else
                21012+92*(s-345)
            else
              if s<351 then
                21288+93*(s-348)
              else
                if s<353 then
                  21567+93*(s-351)
                else
                  21754+94*(s-353)
      else
        if s<380 then
          if s<367 then
            if s<361 then
              if s<358 then
                if s<356 then
                  21942
                else
                  22036+95*(s-356)
              else
                22226+95*(s-358)
            else
              if s<364 then
                22512+96*(s-361)
              else
                22800+97*(s-364)
          else
            if s<373 then
              if s<370 then
                if s<368 then
                  23091
                else
                  23188+98*(s-368)
              else
                23384+98*(s-370)
            else
              if s<376 then
                23679+99*(s-373)
              else
                23976+100*(s-376)
        else
          if s<393 then
            if s<386 then
              if s<383 then
                24376+101*(s-380)
              else
                if s<384 then
                  24679
                else
                  24780+102*(s-384)
            else
              if s<389 then
                24984+102*(s-386)
              else
                25291+103*(s-389)
          else
            if s<399 then
              if s<396 then
                25704+104*(s-393)
              else
                26016+105*(s-396)
            else
              if s<402 then
                if s<400 then
                  26331
                else
                  26436+106*(s-400)
              else
                if s<404 then
                  26648+106*(s-402)
                else
                  26860+107*(s-404)

private theorem slice_0 :
    FiniteBooleanRows.slice 406 32 (row 51 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 406 32 (row 51 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 406 32 (row 51 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 406 32 (row 51 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 406 32 (row 51 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 406 32 (row 51 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 406 32 (row 51 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 406 32 (row 51 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 406 32 (row 51 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 406 32 (row 51 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 406 32 (row 51 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 406 32 (row 51 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 406 32 (row 51 values) 12=true := by decide +kernel

private theorem rows : (List.range (order 51+1)).all (row 51 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<13 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7
  · exact slice_8
  · exact slice_9
  · exact slice_10
  · exact slice_11
  · exact slice_12

theorem profile : Nonempty (Profile 51) :=
  profile_from_rows 51 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData51
