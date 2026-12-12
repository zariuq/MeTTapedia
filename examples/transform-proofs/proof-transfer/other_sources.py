def external(path, group, work, shared):
    if path.endswith(".mg"):
        from hotg import check

        return check(path, group, work, shared)
    if path.startswith("PLFA/"):
        from agda_terms import check

        return check(path, group, work, shared)
    if path.endswith(".dk"):
        from dedukti import check

        return check(path, group, work, shared)
    if path.startswith("MM0/"):
        from mm0 import check

        return check(path, group, work, shared)
    if path.endswith(".sml"):
        from hol_articles import check

        return check(path, group, work, shared)
    raise ValueError(path)
