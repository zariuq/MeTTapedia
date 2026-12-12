"""Verify legacy inherited equations without downgrading the owned module view."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

CHECKER=Path(__file__).with_name('check_lean_export_types.lean')
MODULE='Fixture.LegacyEquationScope'

class LegacyEqScopeTest(unittest.TestCase):
    def test_inherited_legacy_names_are_checked_separately(self):
        lean=Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip())/'bin/lean'
        with tempfile.TemporaryDirectory(prefix='legacy-eq-scope-') as name:
            root=Path(name)
            def emit(label,modern,value,visible=True):
                output=root/(label+'.olean')
                setup=root/(label+'.setup.json')
                setup.write_text(json.dumps(dict(name=MODULE,isModule=modern,importArts={},
                                                 options={},plugins=[],dynlibs=[])))
                head=('module\npublic import Init.Data.Order.Factories\nimport all Init.Data.Order.Factories\n@[expose] public section\n'
                      if modern else 'import Init.Data.Order.Factories\n')
                proof='by unfold Min.leftLeaningOfLE; rfl' if modern else 'Min.leftLeaningOfLE.eq_1 α'
                common='''theorem sameMinimum (α : Type) [LE α] [DecidableLE α] :
  Min.leftLeaningOfLE α = { min := fun a b => if a ≤ b then a else b } :=
  '''+proof+'\n'
                src=head+common+('' if visible else 'private ')+f'def localWitness : Nat := {value}\n'
                built=subprocess.run([lean,'-j1','--setup',setup,'-o',output,'--stdin'],input=src,text=True,
                                     capture_output=True)
                self.assertEqual(built.returncode,0,built.stdout+built.stderr)
                def facets(extensions):
                    return [str(p) for extension in extensions if (p:=output.with_suffix(extension)).is_file()]
                mapping=root/(label+'-map.json')
                mapping.write_text(json.dumps({MODULE:[facets(('.olean','.olean.server','.olean.private')),
                                                       facets(('.ir.sig','.ir'))]}))
                return output,mapping
            orig,old=emit('legacy',False,7)
            for label,value,visible in [('keep',7,True),('changed',8,True),('hidden',7,False)]:
                _,new=emit(label,True,value,visible)
                argv=[lean,'-j1','--run',CHECKER,'--import-map',new,'--baseline-import-map',old,MODULE,orig,
                      '--exact-private','--local-exports','--values','--binders','--exported-imports']
                with self.subTest(candidate=label):
                    if label=='keep':
                        ordinary=subprocess.run(argv,text=True,capture_output=True)
                        self.assertNotEqual(ordinary.returncode,0)
                        self.assertIn('Min.leftLeaningOfLE.eq_1',ordinary.stdout+ordinary.stderr)
                    r=subprocess.run([*argv,'--legacy-inherited-equations'],text=True,capture_output=True)
                    log=r.stdout+r.stderr
                    self.assertEqual(r.returncode==0,label=='keep',log)
                    if label=='keep':
                        self.assertIn('1 inherited equations checked in the legacy reader view',log)
                        self.assertIn('2 existing exported types agree',log)
                    elif label=='changed':
                        self.assertIn('Changed definition localWitness',log)
                    else:
                        self.assertIn('Missing local export localWitness',log)

if __name__=='__main__':
    unittest.main()
